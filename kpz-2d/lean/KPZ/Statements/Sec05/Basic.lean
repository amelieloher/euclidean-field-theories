module

public import KPZ.Defs.Disk
public import KPZ.Defs.Semigroup
public import KPZ.Defs.Sec08
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Section 5: the objects of the two-point problem (pure analysis)

Definitions used by several statements of Section 5 (with Section 2) that need neither the
flow nor the stationary law: the range of parameters, the factor `Γ_h`, the disk profile `χ`,
the free and attracted transfers (5.1), the attracted kernel `p^w_t`, the density of
pairs `R_h`, the lifted means, the reference multiplier `w_D` (5.6), the norm `‖·‖_*` and the
insertion (5.3).

Conventions (Section 5.1): "`0 < d ≤ 1`, `l ≥ 1` and `v > 0`. We use distance to the
origin for `|z|` on `𝕋_l` and write `p_t(X) = ∏_i p_t(x_i)`. Tests of `n` positions are bounded
measurable functions on `𝕋_l^n`." A point of `𝕋_l` is a point of the plane, a test of `n`
positions is a function on `(ℝ²)^n` that is `l`-periodic in each position (`IsPeriodicTest`),
`|x|` is `torusNorm l x`, and `p_t` on `𝕋_l` is `periodize l (heatKernel t)`. Integrals over
`𝕋_l^n` are integrals over `cellPi l n`, the product of the open fundamental cells.

The norm on `Fin n → Plane` is Mathlib's sup norm; where the paper uses the Euclidean length of a
gradient in `(ℝ²)^n` this is said at the definition.
-/

@[expose] public noncomputable section

open MeasureTheory Laplacian
open scoped ENNReal ContDiff

namespace KPZ

/-! ### Parameters -/

/-- The weak range of the parameters `(d, v)` with `u_R ≤ u₀`: `0 < d ≤ 1`, `v > 0`, the
parameters lie below the pole of (2.12), and `0 < u_R ≤ u₀` for `u_R = referenceCoupling η d v`.

Section 5.2: "We write `u = u_R` in the range of Proposition 5.4", that is
`0 < v ≤ v₁` and `(2π)⁻¹ log(R/ε) < 1/𝔞(v)`; Section 5.1:
"`0 < d ≤ 1`"; every statement then adds "whenever `u ≤ u₀`". Also Section 6.2, the
set `𝔚(u₀)` (with the side `l` added there).

The bound `v ≤ v₁` of Proposition 5.4 is not a field: `v₁` is an existential of that
proposition. It is implied when `u₀ ≤ v₁`, since `u_R ≥ v` whenever `0 < u_R` (the test function
`f = 1` in (2.11) has energy `-v`, and `u_R = 0` when the energies are unbounded below). A
statement that holds for some `u₀` holds for every smaller one, so one may take
`u₀ ≤ v₁`. The field `coupling_pos` is automatic in the range of Proposition 5.4 (by (2.12)); it
excludes the value `0` that Lean gives when the energies of (2.11) are unbounded below. -/
structure WeakCoupling (η : Mollifier) (u₀ d v : ℝ) : Prop where
  /-- `d > 0`. -/
  d_pos : 0 < d
  /-- `d ≤ 1`, that is `R ≥ ε`. -/
  d_le_one : d ≤ 1
  /-- `v > 0`. -/
  v_pos : 0 < v
  /-- `(2π)⁻¹ log(1/d) < 1/𝔞(v)`: below the pole of (2.12). -/
  below_pole : (2 * Real.pi)⁻¹ * Real.log (1 / d) < 1 / cutoffCoupling η v
  /-- `u_R > 0`. -/
  coupling_pos : 0 < referenceCoupling η d v
  /-- `u_R ≤ u₀`. -/
  coupling_le : referenceCoupling η d v ≤ u₀

/-- `Γ_h = 1 + (u/2π) log(1/(h ∨ d))` with `u = u_R = referenceCoupling η d v`.

Section 5.2: "`Γ_h = 1 + (u/2π) log(1/(h ∨ d))` for `0 ≤ h ≤ 1`." The same expression
as the `Γ` of `DiskProblem.Stmt`. -/
def gammaFactor (η : Mollifier) (d v h : ℝ) : ℝ :=
  1 + referenceCoupling η d v / (2 * Real.pi) * Real.log (1 / max h d)

/-- The disk minimiser `χ` at cutoff `d` and strength `v` (`w = v ρ_d` not periodised), described
by four of the conclusions of Proposition 5.4 (`DiskProblem.Stmt`): `χ` is smooth and
radial, solves `Δχ + wχ = 0` in `B_1`, and equals `Γ_{|z|}` on `d ≤ |z| ≤ 1`.

Proposition 5.4; Section 2.2: "The minimiser `χ` solves `Δχ + wχ = 0` in `B_1`".
These properties determine `χ` on the closed unit disk (a radial solution of the equation is
determined by its value and radial derivative at `|z| = d`), so a statement assuming
`IsDiskProfile η d v χ` speaks of the minimiser of Proposition 5.4, which provides one. -/
structure IsDiskProfile (η : Mollifier) (d v : ℝ) (χ : Plane → ℝ) : Prop where
  /-- `χ` is `C^∞` on the plane. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- `χ` is radial. -/
  radial : ∀ z z' : Plane, ‖z‖ = ‖z'‖ → χ z = χ z'
  /-- `Δχ + wχ = 0` in the open unit disk. -/
  laplacian_add : ∀ z : Plane, ‖z‖ < 1 →
    Δ χ z + pairPotential η d v z * χ z = 0
  /-- `χ(z) = Γ_{|z|}` for `d ≤ |z| ≤ 1`. -/
  eq_gamma : ∀ z : Plane, d ≤ ‖z‖ → ‖z‖ ≤ 1 → χ z = gammaFactor η d v ‖z‖

/-! ### Tests and the torus -/

/-- `𝕋_l^n` as the product of the open fundamental cells `cell l` (a set of full measure in a
fundamental domain of `(lℤ²)^n`). -/
def cellPi (l : ℝ≥0∞) (n : ℕ) : Set (Fin n → Plane) := Set.univ.pi fun _ => cell l

/-- A test of `n` positions on `𝕋_l`: a function on `(ℝ²)^n` that is `l`-periodic in each
position. Section 5.1. -/
def IsPeriodicTest (l : ℝ≥0∞) {n : ℕ} {E : Type*} (f : (Fin n → Plane) → E) : Prop :=
  ∀ β : Fin n → Plane, (∀ i, β i ∈ lattice l) → ∀ X, f (X + β) = f X

/-- The heat kernel of `½Δ` on `𝕋_l^n`: `p_t(X) = ∏_i p^l_t(x_i)`. Section 5.1. -/
def torusHeat (l : ℝ≥0∞) {n : ℕ} (t : ℝ) (X : Fin n → Plane) : ℝ :=
  ∏ i, periodize l (heatKernel t) (X i)

/-! ### The transfers (5.1) -/

/-- The density of the free transfer of one position,
`q_{r,t}(y | z) = p_{t-r}(y - z) p_r(y) / p_t(z)` on `𝕋_l` (periodised kernels).

Section 5.1: "The free transfer acts in each position by
`q_{r,t}(dy | z) = p_{t-r}(y - z) p_r(y) dy / p_t(z)`." Used for `0 < r < t`. -/
def transferDensity (l : ℝ≥0∞) (r t : ℝ) (z y : Plane) : ℝ :=
  periodize l (heatKernel (t - r)) (y - z) * periodize l (heatKernel r) y /
    periodize l (heatKernel t) z

/-- The free transfer `𝒫_{r,t} f(Z) = ∫ p_{t-r}(X - Z) p_r(X) / p_t(Z) f(X) dX` on `𝕋_l^n`, the
identity for `r ≥ t`.

Section 5.1, (5.1), "with the identity at `r = t` or `n = 0`". For `n = 0`
the integral over the one-point space `Fin 0 → Plane` (of Lebesgue measure one) is `f`. Used for
`0 < r ≤ t` and periodic `f`. -/
def freeTransfer (l : ℝ≥0∞) {n : ℕ} (r t : ℝ) (f : (Fin n → Plane) → ℝ) (Z : Fin n → Plane) :
    ℝ :=
  if r < t then ∫ X in cellPi l n, (∏ i, transferDensity l r t (Z i) (X i)) * f X else f Z

/-- The kernel `p^w_t(Z, X)` of `½Δ + V` on `𝕋_l^n`, `V(X) = ∑_{i<j} w^l(x_i - x_j)`, in `[0, ∞]`:
the Feynman–Kac kernel of `KPZ/Defs/Semigroup.lean` on `(ℝ²)^n` with the periodic potential `V`,
summed over the lifts of the end point.

Section 5.1: "With `p_t^w` the kernel of `½Δ + V` on `𝕋_l^n`". The kernel of the
periodic problem on `𝕋_l^n` is the sum over the lifts `X + β`, `β ∈ (lℤ²)^n`, of the kernel on
`(ℝ²)^n` with the periodic potential (unfolding of the paths; see Step 3 of the proof of
Proposition 5.6). Used for `t > 0`. -/
def attractedKernel (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) {n : ℕ} (t : ℝ)
    (Z X : Fin n → Plane) : ℝ≥0∞ :=
  ∑' β : Fin n → lattice l,
    feynmanKacKernel (pairSumPotential η d v l) 0 t Z (fun i => X i + (β i : Plane))

/-- The attracted transfer `𝒫^w_{r,t} f(Z) = ∫ p^w_{t-r}(Z, X) p_r(X) / p_t(Z) f(X) dX` on
`𝕋_l^n`, the identity for `r ≥ t`.

Section 5.1, (5.1). Used for `0 < r ≤ t` and periodic `f`. -/
def attractedTransfer (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) {n : ℕ} (r t : ℝ)
    (f : (Fin n → Plane) → ℝ) (Z : Fin n → Plane) : ℝ :=
  if r < t then
    ∫ X in cellPi l n, (attractedKernel η d v l (t - r) Z X).toReal *
      (torusHeat l r X / torusHeat l t Z) * f X
  else f Z

/-! ### Pairs and lifted means -/

/-- The density of pairs at scale `h`, `R_h(A) = ∬ ρ_h(y - z) A(dy) A(dz)`, `ρ_h` periodised.

Section 5.3: "For a finite positive measure `A` on `𝕋_l` the density of pairs at
scale `h > 0` is `R_h(A) = ∬ ρ_h(y - z) A(dy) A(dz) = ‖η_h * A‖²_{L²}`." A measure on `𝕋_l` is
a measure on the plane; the integrand is periodic, so only its image on `𝕋_l` matters. Then
`|A|²_w = v R_d(A)`. -/
def pairDensity (η : Mollifier) (l : ℝ≥0∞) (h : ℝ) (A : Measure Plane) : ℝ :=
  ∫ y, ∫ z, periodize l (rescale h η.autocorr) (y - z) ∂A ∂A

/-- The law `Â` of the lifted means of `A` at `B`: draw `y` from `A`, lift it to `y + β`,
`β ∈ lℤ²`, with probabilities proportional to the planar weights `p_B(y + β)`, and take
`(y + β)/B` (a point of the plane, read on `𝕋_l`).

Section 5.3: "For a probability `A` and `1 ≤ B ≤ 2`, the lifted means have law `Â`,
obtained by drawing `y` from `A`, lifting it with the planar weights `p_B` as in (5.1),
and projecting `ỹ/B` to `𝕋_l`." Written as a countable sum of images of `A` with densities. -/
def liftedMeans (l : ℝ≥0∞) (B : ℝ) (A : Measure Plane) : Measure Plane :=
  Measure.sum fun β : lattice l =>
    (A.withDensity fun y => ENNReal.ofReal
      (heatKernel B (y + (β : Plane)) / periodize l (heatKernel B) y)).map
      fun y => B⁻¹ • (y + (β : Plane))

/-! ### The reference multiplier (5.6) -/

/-- `ρ°`: the convolution of `ρ_{1/2}` with the uniform probability on the unit circle,
`ρ°(x) = (2π)⁻¹ ∫_0^{2π} ρ_{1/2}(x - (cos θ, sin θ)) dθ`.

Section 5.2: "Let `ρ°` be the convolution of `ρ_{1/2}` with the uniform probability on
the unit circle." -/
def circleProfile (η : Mollifier) (x : Plane) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
    rescale (1 / 2) η.autocorr (x - !₂[Real.cos θ, Real.sin θ])

/-- The reference multiplier on the plane (not periodised): `w_D = u_{DR} ρ°_D` for `2d ≤ D`,
and `w_D = w` for `D < 2d`. Here `u_{DR} = referenceCoupling η (d/D) v` (radius `DR`, cutoff
`ε/(DR) = d/D`).

Section 5.2, (5.6): "For `2d ≤ D ≤ 1/8` the reference multiplier is
`w_D = u_{DR} ρ°_D`, periodised on `𝕋_l`, and `w_D = w` for `0 < D < 2d`." The statements use
`periodize l (referenceMultiplier η d v D)` and `0 < D ≤ 1/8`. -/
def referenceMultiplier (η : Mollifier) (d v D : ℝ) : Plane → ℝ :=
  if 2 * d ≤ D then fun x => referenceCoupling η (d / D) v * rescale D (circleProfile η) x
  else pairPotential η d v

/-! ### The norm `‖·‖_*` -/

/-- `‖f‖_* = ‖f‖_∞ + sup_X |∇f(X)| / (1 + ∑_i |x_i|)` in `[0, ∞]`, `|x_i|` the distance to the
origin on `𝕋_l`.

Section 5.4: "For a continuously differentiable real test `f` of `n` positions let
`‖f‖_*` be the sum of `‖f‖_∞` and the supremum of `|∇f(X)| / (1 + ∑_i |x_i|)` over `X ∈ 𝕋_l^n`."
`|∇f(X)|` is the Euclidean length of the gradient in the `2n` coordinates, written as in `gradSq`
(`Gauss.lean`); the operator norm of `fderiv ℝ f X` belongs to the sup norm of `Fin n → Plane`
and is not used here. -/
def starNorm (l : ℝ≥0∞) {n : ℕ} (f : (Fin n → Plane) → ℝ) : ℝ≥0∞ :=
  (⨆ X, ‖f X‖ₑ) +
    ⨆ X, ENNReal.ofReal (Real.sqrt (∑ i,
        ‖(fderiv ℝ f X).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i)‖ ^ 2)) /
      ENNReal.ofReal (1 + ∑ i, torusNorm l (X i))

/-! ### The insertion (5.3) -/

/-- The first `n` of `n + 2` positions. -/
def firstPositions {n : ℕ} (X : Fin (n + 2) → Plane) : Fin n → Plane :=
  fun i => X (Fin.castAdd 2 i)

/-- The insertion with multiplier `W`, for a test and its products with the first two powers of `𝗓`.

Section 5.1, (5.3): "the insertion `ℐ_{n,𝗓}` sends a test `f` of `n`
positions to the symmetrisation over `n + 2` positions of
`f(x_1, …, x_n)(∑_{i<j≤n} w(x_i - x_j) + (𝗓 - n) ∑_{i≤n} w(x_i - x_{n+1})
+ ½(𝗓 - n)(𝗓 - n - 1) w(x_{n+1} - x_{n+2}))`."

Here `f₀, f₁, f₂` stand for `f, 𝗓f, 𝗓²f`, and `(𝗓 - n)f = f₁ - n f₀`,
`(𝗓 - n)(𝗓 - n - 1)f = f₂ - (2n+1) f₁ + n(n+1) f₀`. The three readings of the text are instances:
* a real `𝗓`: `insertionAt` (`insertionAt_eq` is the display above);
* coefficients of polynomials in `𝗓`: `insertion` (multiplication by `𝗓` shifts the coefficients);
* a weight `G(𝒴_t)` in place of `e^{𝗓𝒴_t}` in (5.4): `f_j = G^{(j)}(𝒴_t) f`, since the
  `j`-th derivative of `e^{𝗓y}` in `y` is `𝗓^j e^{𝗓y}` (`ValueAlongFlow.Stmt`).

Symmetrisation is the average over the permutations of the `n + 2` positions. `W` is the multiplier
(`w^l`, or `w_D` periodised, Section 5.2: "We write `ℐ^D_{n,𝗓}` for (5.3) with
this multiplier"). -/
def insertionJet (W : Plane → ℝ) {n : ℕ} (f₀ f₁ f₂ : (Fin n → Plane) → ℝ)
    (X : Fin (n + 2) → Plane) : ℝ :=
  ((Nat.factorial (n + 2) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 2)),
    (f₀ (firstPositions (X ∘ σ)) * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        W (X (σ (Fin.castAdd 2 i)) - X (σ (Fin.castAdd 2 j)))) +
      (f₁ (firstPositions (X ∘ σ)) - n * f₀ (firstPositions (X ∘ σ))) *
        (∑ i : Fin n, W (X (σ (Fin.castAdd 2 i)) - X (σ (Fin.natAdd n 0)))) +
      (f₂ (firstPositions (X ∘ σ)) - (2 * n + 1) * f₁ (firstPositions (X ∘ σ)) +
          n * (n + 1) * f₀ (firstPositions (X ∘ σ))) / 2 *
        W (X (σ (Fin.natAdd n 0)) - X (σ (Fin.natAdd n 1))))

/-- The insertion `ℐ_{n,𝗓}` at a real value of `𝗓` ((5.4); Lemma 5.2 is `𝗓 = 0`).

Section 5.1, (5.3); the paper's formula is `insertionAt_eq`. -/
def insertionAt (W : Plane → ℝ) {n : ℕ} (z : ℝ) (f : (Fin n → Plane) → ℝ) :
    (Fin (n + 2) → Plane) → ℝ :=
  insertionJet W f (fun x => z * f x) fun x => z ^ 2 * f x

/-- The display (5.3), Section 5.1. -/
theorem insertionAt_eq (W : Plane → ℝ) {n : ℕ} (z : ℝ) (f : (Fin n → Plane) → ℝ)
    (X : Fin (n + 2) → Plane) :
    insertionAt W z f X =
      ((Nat.factorial (n + 2) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 2)),
        f (firstPositions (X ∘ σ)) * ((∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
            W (X (σ (Fin.castAdd 2 i)) - X (σ (Fin.castAdd 2 j)))) +
          (z - n) * (∑ i : Fin n, W (X (σ (Fin.castAdd 2 i)) - X (σ (Fin.natAdd n 0)))) +
          (z - n) * (z - n - 1) / 2 *
            W (X (σ (Fin.natAdd n 0)) - X (σ (Fin.natAdd n 1)))) := by
  unfold insertionAt insertionJet
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- The insertion `ℐ_{n,𝗓}` coefficientwise in `𝗓`: a test with values polynomial in `𝗓` is the
sequence `f c` of its coefficients (`c ∈ ℕ`), and `insertion W f c` is the coefficient of `𝗓^c`.

Section 5.5: "we use (5.3) in `ℝ[𝗓]/(𝗓^{k+1})`". Coefficients of negative index
are `0`. Coefficient `c` depends only on the coefficients `c, c-1, c-2` of `f`, so computing with
all coefficients and reading those with `c ≤ k` is computing in `ℝ[𝗓]/(𝗓^{k+1})`. -/
def insertion (W : Plane → ℝ) {n : ℕ} (f : ℕ → (Fin n → Plane) → ℝ) (c : ℕ) :
    (Fin (n + 2) → Plane) → ℝ :=
  insertionJet W (f c) (if 1 ≤ c then f (c - 1) else 0) (if 2 ≤ c then f (c - 2) else 0)

end KPZ
