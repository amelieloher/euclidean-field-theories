module

public import Phi44Eps.Defs.Core.Running
public import Phi44Eps.Defs.S5.Volume

/-!
# Measures on lattice configurations, and the operations of the flow

Paper `paper/phi44eps.tex`, lines 1673–1692, 1706–1722, 1742–1760, 1778–1826, 1856–1872, 1911–1917.

**Encoding.** Every measure of Section 7 is carried by configurations of points of `R⁻¹ℤ³` modulo translations, and the paper describes it by its weights `w(x)`, where `x` runs over
the lattice configurations modulo translations (line 1787). Here such a signed measure *is* its weight function: a function `w : (ι → Site) → ℝ` which does not change if all points
are translated. The sum over configurations modulo translations is the sum over `PinnedFamily Site m`, the families with first point `0`. So
* `∫ f dμ` is `shapeIntegral R w f = ∑ₓ w(x) f(x/R)`, the total mass is `shapeMass w = ∑ₓ w(x)`,
* the paper's `μ̇_R` ("derivative at fixed lattice points") is `x ↦ R ∂_R w_R(x)`; the statements give it as `HasDerivAt (fun r => w r x) (R⁻¹ * …) R`,
* the index set `ι` is arbitrary, since a join uses families such as `B ∪ {a}`; `attachSite x a` is the family `x` with the site `a` added, indexed by `Option ι`.
The positive measures `P_R`, `μ_{n,R}` of the core (`runningProfile`, `runningShape`) have the weights `profileWeight`, `shapeWeight`: see `lintegral_runningProfile`,
`lintegral_runningShape` below.

All series below converge absolutely if `0 < R` and `χ_R < ∞`; the statement is `ShapeSeries.Stmt`, and `ShapeSeriesConverge` is asserted by each statement that reads them.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-! ### The insertion of a quadratic term -/

section Insertion

variable {X ι : Type*}

/-- The family `B ∪ {a}`: the site `a` is added to the family `x` (line 1692). The new index is `none`. -/
def attachSite (x : ι → X) (a : X) : Option ι → X := fun o => o.elim a x

variable [Fintype ι] [DecidableEq ι]

/-- The sum over the sets `B ⊂ I` with an odd number of elements in e.flow.insertion (line 1698), `∑_B V(B ∪ {a}) V((I∖B) ∪ {b})`, for the law `μ` and `I = (x_i)`. -/
def insertionPairs (μ : Measure (X → ℝ)) (x : ι → X) (a b : X) : ℝ :=
  ∑ B : Finset ι with Odd #B,
    signedCumulant μ (attachSite (fun i : B => x i) a) * signedCumulant μ (attachSite (fun i : (Bᶜ : Finset ι) => x i) b)

/-- The right side of e.flow.insertion (line 1698):
`½ ∑_{a,b} Q(a,b) (∑_{B ⊂ I, |B| odd} V(B ∪ {a}) V((I∖B) ∪ {b}) - V(I ∪ {a,b}))` for the law `μ` and the family `I = (x_i)`. On `ℤ³` the matrix is `Q(a-b)`. -/
def insertionDeriv (Q : X → X → ℝ) (μ : Measure (X → ℝ)) (x : ι → X) : ℝ :=
  1 / 2 * ∑' p : X × X, Q p.1 p.2 * (insertionPairs μ x p.1 p.2 - signedCumulant μ (attachSite (attachSite x p.1) p.2))

end Insertion

/-- The kernel `α d_R K_R = -R ∂_R D_R` (line 201), which stands in place of `Q` in the equation in `R` (line 1701). Section 14 calls it `Q_R` (line 5050). -/
def flowKernel (ε R : ℝ) (x : Site) : ℝ := alphaExp ε * cutMass ε R * smoothingKernel R x

/-- The kernel of the additional energy of the law (e.flow.law, line 1687): `D_R - sQ`. -/
def insertedCutoff (ε R s : ℝ) (Q : Site → ℝ) (x : Site) : ℝ := cutKernel ε R x - s * Q x

/-- The law (e.flow.law, line 1687): the weight of `E_R` multiplied by `exp((s/2) ∑ Q(x-y)φ(x)φ(y))`. For `s = 0` it is `E_R`. -/
def insertedLaw (ε : ℝ) (g : ℝ≥0∞) (lam R s : ℝ) (Q : Site → ℝ) : Measure Field := latticeLaw ε g lam (insertedCutoff ε R s Q) 0

theorem insertedLaw_zero (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (Q : Site → ℝ) : insertedLaw ε g lam R 0 Q = cutLaw ε g lam R 0 := by
  have h : insertedCutoff ε R 0 Q = cutKernel ε R := by funext x; simp [insertedCutoff]
  rw [insertedLaw, h]

/-! ### Weights, integrals and norms -/

/-- The convolution `(f * g)(x) = ∑_y f(y) g(x-y)` of two functions on `ℤ³`. -/
def siteConv (f g : Site → ℝ) (x : Site) : ℝ := ∑' y : Site, f y * g (x - y)

/-- `∫ f dμ` for the signed measure `μ = ∑ₓ w(x) δ_{[x/R]}` (line 1787). -/
def shapeIntegral {m : ℕ} (R : ℝ) (w : (Fin m → Site) → ℝ) (f : (Fin m → Space) → ℝ) : ℝ :=
  ∑' x : PinnedFamily Site m, w x.1 * f fun i => scaledSite R (x.1 i)

/-- The total mass of the signed measure with the weights `w`. For `w ≥ 0` it is the total variation `|μ|`. -/
def shapeMass {m : ℕ} (w : (Fin m → Site) → ℝ) : ℝ := ∑' x : PinnedFamily Site m, w x.1

/-- `f` is a function of configurations modulo translations and has Lipschitz constant one, `|f(z) - f(z')| ≤ ∑_i |z_i - z_i'|` (line 1911). -/
def IsLipschitzTest {m : ℕ} (f : (Fin m → Space) → ℝ) : Prop :=
  (∀ (z : Fin m → Space) (c : Space), f (fun i => z i + c) = f z) ∧ ∀ z z' : Fin m → Space, |f z - f z'| ≤ ∑ i, ‖z i - z' i‖

/-- The norm `‖E‖_Lip = sup_f ∫ f dE` over the functions with Lipschitz constant one (e.flow.norms, line 1914), in `[0,∞]`. It is `∞` if the total mass is not zero. The function
`f = 0` is admitted and `-f` with `f`, so clipping at `0` changes nothing. -/
def lipNorm {m : ℕ} (R : ℝ) (w : (Fin m → Site) → ℝ) : ℝ≥0∞ :=
  ⨆ (f : (Fin m → Space) → ℝ) (_ : IsLipschitzTest f), ENNReal.ofReal (shapeIntegral R w f)

/-- The norm `‖E‖_BL = sup_{|f| ≤ 1} ∫ f dE` over the functions with Lipschitz constant one and `|f| ≤ 1` (e.flow.norms, line 1914), in `[0,∞]`. -/
def blNorm {m : ℕ} (R : ℝ) (w : (Fin m → Site) → ℝ) : ℝ≥0∞ :=
  ⨆ (f : (Fin m → Space) → ℝ) (_ : IsLipschitzTest f ∧ ∀ z, |f z| ≤ 1), ENNReal.ofReal (shapeIntegral R w f)

/-! ### The operations of the flow (lines 1801–1815) -/

section Operations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The measure `μ^{(i)}`: the point `z_i` is displaced by an independent random vector with the law of weights `q` (line 1803). -/
def jumpShape (q : Site → ℝ) (i : ι) (w : (ι → Site) → ℝ) (x : ι → Site) : ℝ := ∑' b : Site, q (x i - b) * w (Function.update x i b)

omit [Fintype ι] [DecidableEq ι] in
/-- The contact `𝒞μ` (line 1806): the last two points are joined by the kernel `k_R(z) = R³ K_R(Rz)` and removed. The two removed points are the ones that are attached to `x`. -/
def contactShape (R : ℝ) (w : (Option (Option ι) → Site) → ℝ) (x : ι → Site) : ℝ :=
  ∑' p : Site × Site, R ^ 3 * smoothingKernel R (p.1 - p.2) * w (attachSite (attachSite x p.1) p.2)

/-- The join `𝒥_B(μ,μ')` (line 1812): `μ` lives on `(z_i)_{i ∈ B}, a`, `μ'` on `(z_i)_{i ∉ B}, b`, and `b - a` has the law `K_R`. -/
def joinShape (R : ℝ) (B : Finset ι) (w : (Option B → Site) → ℝ) (w' : (Option (Bᶜ : Finset ι) → Site) → ℝ) (x : ι → Site) : ℝ :=
  ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) * (w (attachSite (fun i : B => x i) p.1) * w' (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2))

omit [DecidableEq ι] in
/-- The law, modulo translations, of points `z_i = w + v_i` with independent `v_i` that have the weights `q_i`: `∑_w ∏_i q_i(x_i - w)`. -/
def starShape (q : ι → Site → ℝ) (x : ι → Site) : ℝ := ∑' w : Site, ∏ i, q i (x i - w)

/-- The law, modulo translations, of points `z_i = w + v_i` for `i ∈ B` and `z_i = w' + v_i` for `i ∉ B`, with independent `v_i` that have the weights `q_i`, and `w' - w` that has the
weights `q₀` (line 1861). -/
def pairShape (B : Finset ι) (q₀ : Site → ℝ) (q : ι → Site → ℝ) (x : ι → Site) : ℝ :=
  ∑' p : Site × Site, q₀ (p.2 - p.1) * ∏ i, q i (x i - if i ∈ B then p.1 else p.2)

end Operations

/-- The ten splits of `{1,…,6}` into two triples `B` and `Bᶜ` (line 1854), each represented by the triple `B` that contains the first index. -/
def tripleSplits : Finset (Finset (Fin 6)) := {B | #B = 3 ∧ 0 ∈ B}

theorem card_tripleSplits : #tripleSplits = 10 := by decide

/-! ### The running measures and the loops -/

section Running

variable (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ)

/-- The weights `G_R(x)/χ_R` of `P_R` (line 228). -/
def profileWeight (x : Site) : ℝ := twoPoint (cutLaw ε g lam R 0) x / cutChi ε g lam R

/-- The weights `R^{nα-3(n-1)} χ_R^{-2n} V_n(x)` of `μ_{n,R}` (e.mun, line 230), for a family of sites with any index type with `2n` elements. -/
def shapeWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Site) : ℝ :=
  R ^ (((Fintype.card ι / 2 : ℕ) : ℝ) * alphaExp ε - 3 * (((Fintype.card ι / 2 : ℕ) : ℝ) - 1)) / cutChi ε g lam R ^ (2 * (Fintype.card ι / 2)) *
    signedCumulant (cutLaw ε g lam R 0) x

/-- `∑_{x₂,…,x_{2n}} ∑_{a,b} K_R(a-b) V_{n+1}(0,x₂,…,x_{2n},a,b)`: the sums in e.flow.rho (`n = 1`) and e.flow.sigma (`n = 2`), lines 1753–1758. -/
def loopSum (n : ℕ) : ℝ :=
  ∑' p : PinnedFamily Site (2 * n) × Site × Site,
    smoothingKernel R (p.2.1 - p.2.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2)

/-- `ρ_R = (α d_R/(2χ_R)) ∑_{x,a,b} K_R(a-b) V₂(0,x,a,b)` (e.flow.rho, line 1751). -/
def massLoop : ℝ := alphaExp ε * cutMass ε R / (2 * cutChi ε g lam R) * loopSum ε g lam R 1

/-- `σ_R = (α d_R R^ε/(12 g_R χ_R⁴)) ∑_{x₂,x₃,x₄,a,b} K_R(a-b) V₃(0,x₂,x₃,x₄,a,b)` (e.flow.sigma, line 1753). -/
def couplingLoop : ℝ :=
  alphaExp ε * cutMass ε R * R ^ ε / (12 * runningCoupling ε g lam R * cutChi ε g lam R ^ 4) * loopSum ε g lam R 2

/-- `η_R = ρ_R P_R - (α y_R χ̄_R²/2) 𝒞μ_{2,R}` (e.flow.eta, line 1822), a signed measure on configurations of two points, with `z₂ - z₁` as the variable. -/
def profileDefect (x : Site) : ℝ :=
  massLoop ε g lam R * profileWeight ε g lam R x -
    alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 * contactShape R (shapeWeight ε g lam R) (![0, x] : Fin 2 → Site)

/-- The weights of the law `P_R * K_R` of a jump (line 1803). -/
def jumpWeight : Site → ℝ := siteConv (profileWeight ε g lam R) (smoothingKernel R)

/-- `𝒯_R μ = α y_R ∑_i (μ^{(i)} - μ)` (line 1804). -/
def jumpGenerator {ι : Type*} [Fintype ι] [DecidableEq ι] (w : (ι → Site) → ℝ) (x : ι → Site) : ℝ :=
  alphaExp ε * runningMass ε g lam R * ∑ i, (jumpShape (jumpWeight ε g lam R) i w x - w x)

/-! ### Leading terms and remainders (lines 1856–1872) -/

/-- `Π_R`: the law of `[z₁,…,z₄]` with independent points of law `P_R` (line 1858), for any index type (with four elements in the paper). -/
def quarticTree {ι : Type*} [Fintype ι] (x : ι → Site) : ℝ := starShape (fun _ => profileWeight ε g lam R) x

/-- `Π_R^B` (line 1859): the points in `B` are displaced from `w`, the others from `w'`, and `w' - w` has the law `P_R`. -/
def sexticTree {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Finset ι) (x : ι → Site) : ℝ :=
  pairShape B (profileWeight ε g lam R) (fun _ => profileWeight ε g lam R) x

/-- `Π_R[η]`: the sum of the measures in which one of the laws `P_R` in the construction of `Π_R` is replaced by `η` (line 1871). -/
def quarticTreeDeriv (η : Site → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Site) : ℝ :=
  ∑ j, starShape (Function.update (fun _ => profileWeight ε g lam R) j η) x

/-- `Π_R^B[η]`: the corresponding sum of seven measures (line 1872); the first term replaces the law of `w' - w`. -/
def sexticTreeDeriv (η : Site → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Finset ι) (x : ι → Site) : ℝ :=
  pairShape B η (fun _ => profileWeight ε g lam R) x +
    ∑ j, pairShape B (profileWeight ε g lam R) (Function.update (fun _ => profileWeight ε g lam R) j η) x

/-- `E_{4,R} = μ_{2,R} - 6g_R Π_R` (e.flow.remainders, line 1868), for any index type with four elements. -/
def quarticRemainder {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Site) : ℝ :=
  shapeWeight ε g lam R x - 6 * runningCoupling ε g lam R * quarticTree ε g lam R x

/-- `E_{6,R} = μ_{3,R} - 36 χ̄_R g_R² ∑_B Π_R^B`, with the sum over the ten splits (e.flow.remainders, line 1868). -/
def sexticRemainder (x : Fin 6 → Site) : ℝ :=
  shapeWeight ε g lam R x - 36 * scaledChi ε g lam R * runningCoupling ε g lam R ^ 2 * ∑ B ∈ tripleSplits, sexticTree ε g lam R B x

/-- `F_{4,R}`: the last three terms of e.flow.E4 (lines 1877, 2116). -/
def quarticForcing (x : Fin 4 → Site) : ℝ :=
  6 * runningCoupling ε g lam R * couplingLoop ε g lam R * quarticTree ε g lam R x -
    alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / 2 * contactShape R (shapeWeight ε g lam R) x -
    6 * runningCoupling ε g lam R * quarticTreeDeriv ε g lam R (profileDefect ε g lam R) x

/-- `F_{6,R}`: the terms of e.flow.E6 after the first two (lines 1879–1881, 2116). -/
def sexticForcing (x : Fin 6 → Site) : ℝ :=
  -(36 * scaledChi ε g lam R * runningCoupling ε g lam R ^ 2 * ∑ B ∈ tripleSplits,
      (sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x +
        (massLoop ε g lam R - 2 * couplingLoop ε g lam R) * sexticTree ε g lam R B x)) +
    alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R *
      (∑ B ∈ tripleSplits, (joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x -
          36 * runningCoupling ε g lam R ^ 2 * joinShape R B (quarticTree ε g lam R) (quarticTree ε g lam R) x) -
        1 / 2 * contactShape R (shapeWeight ε g lam R) x)

/-- `e_R` (e.flow.error, lines 2030–2033):
`2α y_R χ̄_R² g_R ∫ k_R(z₃-z₄) dE_{4,R} - (α y_R χ̄_R/12) ∫ k_R(z₅-z₆) dE_{6,R}`. On `R⁻¹ℤ³` the kernel is `k_R(x/R) = R³K_R(x)`. -/
def couplingError : ℝ :=
  2 * alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 * runningCoupling ε g lam R *
      (∑' x : PinnedFamily Site 4, R ^ 3 * smoothingKernel R (x.1 2 - x.1 3) * quarticRemainder ε g lam R x.1) -
    alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / 12 *
      ∑' x : PinnedFamily Site 6, R ^ 3 * smoothingKernel R (x.1 4 - x.1 5) * sexticRemainder ε g lam R x.1

/-- The law `E_R` exists, `χ_R` and `g_R` are positive and finite, and all series in the flow equations converge absolutely, after summation over the configurations modulo translations as
well, and with a weight that grows exponentially in the size of the configuration. The series for a fixed configuration are parts of these sums, by translation invariance. In `star` and
`pair` each edge has the weights of `P_R` or of `η_R`. -/
structure ShapeSeriesConverge : Prop where
  lawExists : LatticeLawExists ε g lam (cutKernel ε R) 0
  chi_lt_top : cutSusceptibility ε g lam R < ⊤
  chi_pos : 0 < cutChi ε g lam R
  coupling_pos : 0 < runningCoupling ε g lam R
  /-- `P_R` is a probability measure, and all its weights are nonnegative. -/
  profile : (∀ x, 0 ≤ profileWeight ε g lam R x) ∧ HasSum (profileWeight ε g lam R) 1
  /-- The cumulants are nonnegative, and `μ_{n,R}` has exponential moments. -/
  shape : ∀ n : ℕ, 1 ≤ n → (∀ x : Fin (2 * n) → Site, 0 ≤ signedCumulant (cutLaw ε g lam R 0) x) ∧
    ∃ c > 0, Summable fun x : PinnedFamily Site (2 * n) => signedCumulant (cutLaw ε g lam R 0) x.1 * Real.exp (c * familyNorm x.1)
  /-- The contacts `𝒞μ_{n+1,R}`. -/
  contact : ∀ n : ℕ, 1 ≤ n → ∃ c > 0, Summable fun p : PinnedFamily Site (2 * n) × Site × Site =>
    smoothingKernel R (p.2.1 - p.2.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2) * Real.exp (c * familyNorm p.1.1)
  /-- The products in e.flow.insertion: the joins, and the jumps if `B` or its complement has one element. -/
  join : ∀ n : ℕ, 1 ≤ n → ∃ c > 0, Summable fun p : PinnedFamily Site (2 * n) × Site × Site =>
    smoothingKernel R (p.2.1 - p.2.2) * insertionPairs (cutLaw ε g lam R 0) p.1.1 p.2.1 p.2.2 * Real.exp (c * familyNorm p.1.1)
  /-- `Π_R` and `Π_R[η_R]`. -/
  star : ∀ (m : ℕ) (q : Fin m → Site → ℝ), 1 ≤ m → (∀ i, q i = profileWeight ε g lam R ∨ q i = profileDefect ε g lam R) →
    ∃ c > 0, Summable fun p : PinnedFamily Site m × Site => (∏ i, q i (p.1.1 i - p.2)) * Real.exp (c * familyNorm p.1.1)
  /-- `Π_R^B` and `Π_R^B[η_R]`. -/
  pair : ∀ (m : ℕ) (B : Finset (Fin m)) (q₀ : Site → ℝ) (q : Fin m → Site → ℝ), 1 ≤ m → B.Nonempty → (Bᶜ : Finset (Fin m)).Nonempty →
    (q₀ = profileWeight ε g lam R ∨ q₀ = profileDefect ε g lam R) → (∀ i, q i = profileWeight ε g lam R ∨ q i = profileDefect ε g lam R) →
    ∃ c > 0, Summable fun p : PinnedFamily Site m × Site × Site =>
      q₀ (p.2.2 - p.2.1) * (∏ i, q i (p.1.1 i - if i ∈ B then p.2.1 else p.2.2)) * Real.exp (c * familyNorm p.1.1)

end Running

/-! ### Checks -/

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The weights of the measure `μ_{n,R}` of the core. -/
theorem shapeWeight_fin (n : ℕ) (x : Fin (2 * n) → Site) :
    shapeWeight ε g lam R x = R ^ (n * alphaExp ε - 3 * (n - 1)) / cutChi ε g lam R ^ (2 * n) * signedCumulant (cutLaw ε g lam R 0) x := by
  have h : Fintype.card (Fin (2 * n)) / 2 = n := by simp
  rw [shapeWeight, h]

/-- An integral against `P_R` is a sum over the sites. -/
theorem lintegral_runningProfile (f : Space → ℝ≥0∞) :
    ∫⁻ z, f z ∂runningProfile ε g lam R = ∑' x : Site, ENNReal.ofReal (profileWeight ε g lam R x) * f (scaledSite R x) := by
  simp [runningProfile, lintegral_sum_measure, profileWeight]

/-- An integral against `μ_{n,R}` is a sum over the configurations modulo translations. -/
theorem lintegral_runningShape (n : ℕ) (f : (Fin (2 * n) → Space) → ℝ≥0∞) :
    ∫⁻ z, f z ∂runningShape ε g lam R n =
      ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (shapeWeight ε g lam R x.1) * f fun i => scaledSite R (x.1 i) := by
  simp [runningShape, lintegral_sum_measure, shapeWeight_fin]

/-- Every measure has norm at least zero: `lipNorm` contains the test function `0`; two weights with the same values on pinned families have the same norm. -/
theorem lipNorm_congr {m : ℕ} {w w' : (Fin m → Site) → ℝ} (h : ∀ x : PinnedFamily Site m, w x.1 = w' x.1) : lipNorm R w = lipNorm R w' := by
  simp [lipNorm, shapeIntegral, h]

end Phi44Eps
