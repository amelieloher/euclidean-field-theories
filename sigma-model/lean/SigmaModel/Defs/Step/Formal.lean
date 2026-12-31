module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import SigmaModel.Defs.Spins

/-!
# x.s67.algebra: the formal local algebra (paper, L1899-L1934)

Near alignment every term of the log density is a function of the scalar products of a pole
`e ∈ 𝕊^d`, tangent vectors `v_Y ∈ e^⊥` for the output spins, and ambient Gaussian vectors `Z_x` for
the fine sites (L1924-L1927). Its expansion in `g` is a power series in `g` whose coefficients are
absolutely convergent sums of monomials in these scalar products.

* `Leg X X'` = pole, `v_Y`, `Z_x`. A *letter* is an unordered pair of legs, the scalar product.
* `Gram X X'` = formal power series in the letters: a real coefficient for each monomial. It is a
  commutative ring of Mathlib, so the algebraic identities of the step are proved by `ring`.
* `Formal X X'` = power series in `g` over `Gram`; `FormalVec` = formal combinations of legs.
* `formalSum`: infinite sums, coefficient by coefficient (`tsum`); read where they are absolutely
  convergent, which `FormalBounds` proves in anchored weights.
* `gramMean n C`: the Gaussian expectation over `Z ~ N(0, C ⊗ I_n)`. On a polynomial it is
  `exp(Δ_C/2)` at `Z = 0`, with `Δ_C` written in the letters. So it is an explicit finite sum for
  each monomial; closed loops give the factor `n`.

Coefficients, not functions, carry the norms: for `n = 3` the fifteen pairings of six tangent
vectors are linearly dependent.
-/

@[expose] public section

namespace SigmaModel

/-- The vectors of the expansion: the pole `e`, the output field `v_Y`, the noise `Z_x`. -/
inductive Leg (X X' : Type) : Type where
  /-- the pole `e` -/
  | pole
  /-- the tangent vector `v_Y` of an output spin -/
  | out (Y : X')
  /-- the Gaussian vector `Z_x` of a fine site, in the ambient space -/
  | noise (x : X)

/-- Formal power series in the scalar products of legs. -/
abbrev Gram (X X' : Type) : Type := MvPowerSeries (Sym2 (Leg X X')) ℝ

/-- Power series in `g` with coefficients in `Gram`. -/
abbrev Formal (X X' : Type) : Type := PowerSeries (Gram X X')

/-- Formal vectors: a coefficient for each leg. -/
abbrev FormalVec (X X' : Type) : Type := Leg X X' → Formal X X'

variable {X X' : Type}

/-- The scalar product of two legs, with `e · e = 1` and `e · v_Y = 0`. -/
noncomputable def letterPoly : Leg X X' → Leg X X' → MvPolynomial (Sym2 (Leg X X')) ℝ
  | .pole, .pole => 1
  | .pole, .out _ => 0
  | .out _, .pole => 0
  | a, b => MvPolynomial.X s(a, b)

/-- The letter as a formal series. -/
noncomputable def letter (a b : Leg X X') : Gram X X' := (letterPoly a b : Gram X X')

/-- An infinite sum in `Gram`, coefficient by coefficient. -/
noncomputable def gramSum {ι : Type*} (f : ι → Gram X X') : Gram X X' :=
  fun m => ∑' i, MvPowerSeries.coeff m (f i)

/-- Absolute summability of the coefficients of the terms passed to `gramSum`. -/
def Gram.SummableFamily {ι : Type*} (f : ι → Gram X X') : Prop :=
  ∀ m, Summable fun i => |MvPowerSeries.coeff m (f i)|

/-- Absolute summability before `formalSum` at the powers used in the expansion. -/
def Formal.SummableThrough {ι : Type*} (d : ℕ) (f : ι → Formal X X') : Prop :=
  ∀ j ≤ d, Gram.SummableFamily fun i => PowerSeries.coeff j (f i)

/-- An infinite sum in `Formal`, coefficient by coefficient. -/
noncomputable def formalSum {ι : Type*} (f : ι → Formal X X') : Formal X X' :=
  PowerSeries.mk fun j => gramSum fun i => PowerSeries.coeff j (f i)

/-- The variable `g`. -/
noncomputable def formalG : Formal X X' := PowerSeries.X

/-! ### Vectors -/

/-- The vector which is one leg. -/
noncomputable def legVec (a : Leg X X') : FormalVec X X' := by
  classical exact Pi.single a 1

/-- The scalar product of two formal vectors. Each coefficient is a finite sum. -/
noncomputable def formalDot (U W : FormalVec X X') : Formal X X' :=
  formalSum fun p : Leg X X' × Leg X X' => U p.1 * W p.2 * PowerSeries.C (letter p.1 p.2)

/-- `U - (T·U) T`, the projection `Π_T U` for a unit vector `T`. -/
noncomputable def formalTang (T U : FormalVec X X') : FormalVec X X' := U - formalDot T U • T

/-- `(K U)_h = ∑_x K_{hx} U_x`. -/
noncomputable def kerVec {A B : Type*} (K : A → B → ℝ) (U : B → FormalVec X X') (h : A) :
    FormalVec X X' :=
  fun a => formalSum fun x => K h x • U x a

/-- The coefficientwise sums of a kernel applied to a formal vector field. -/
def FormalVec.HasKernelSums {A B : Type*} (K : A → B → ℝ)
    (U : B → FormalVec X X') : Prop :=
  ∀ h a, Formal.SummableThrough 7 fun x => K h x • U x a

/-! ### Functions of small arguments

The arguments below are of order `g²`, and the step uses powers of `g` through six. So Taylor
polynomials of degree three are exact there. -/

/-- `√(1 - t)`. -/
noncomputable def formalSqrt (t : Formal X X') : Formal X X' :=
  1 - (1 / 2 : ℝ) • t - (1 / 8 : ℝ) • t ^ 2 - (1 / 16 : ℝ) • t ^ 3

/-- `(1 - t)^{-1/2}`. -/
noncomputable def formalInvSqrt (t : Formal X X') : Formal X X' :=
  1 + (1 / 2 : ℝ) • t + (3 / 8 : ℝ) • t ^ 2 + (5 / 16 : ℝ) • t ^ 3

/-- `-log(1 - t)/2`. -/
noncomputable def formalHalfLog (t : Formal X X') : Formal X X' :=
  (1 / 2 : ℝ) • t + (1 / 4 : ℝ) • t ^ 2 + (1 / 6 : ℝ) • t ^ 3

/-! ### Gaussian expectation -/

/-- The covariance of two legs, symmetrised; zero unless both are noise. -/
noncomputable def legCov (C : X → X → ℝ) : Leg X X' → Leg X X' → ℝ
  | .noise x, .noise y => (C x y + C y x) / 2
  | _, _ => 0

/-- `Δ_C (a·b)/2 = n C(a,b)`. -/
noncomputable def letterTrace (n : ℕ) (C : X → X → ℝ) (s : Sym2 (Leg X X')) : ℝ :=
  s.lift ⟨fun a b => n * legCov C a b, fun a b => by
    cases a <;> cases b <;> simp [legCov, add_comm]⟩

/-- `∑_{xy} C_{xy} ∂_{Z_x}(a·b) · ∂_{Z_y}(c·d)`, the letters which appear when a leg of `s` is
paired with a leg of `t`. -/
noncomputable def letterJoin (C : X → X → ℝ) (s t : Sym2 (Leg X X')) :
    MvPolynomial (Sym2 (Leg X X')) ℝ :=
  Sym2.lift₂ ⟨fun a b c d => legCov C a c • letterPoly b d + legCov C a d • letterPoly b c +
      legCov C b c • letterPoly a d + legCov C b d • letterPoly a c,
    fun _ _ _ _ => ⟨by ring, by ring⟩⟩ s t

open Classical in
/-- `Δ_C/2` on polynomials in the letters, by the chain rule. It lowers the number of letters. -/
noncomputable def gramHeat (n : ℕ) (C : X → X → ℝ) (p : MvPolynomial (Sym2 (Leg X X')) ℝ) :
    MvPolynomial (Sym2 (Leg X X')) ℝ :=
  ∑ s ∈ p.vars, letterTrace n C s • MvPolynomial.pderiv s p +
    (1 / 2 : ℝ) • ∑ s ∈ p.vars, ∑ t ∈ p.vars,
      letterJoin C s t * MvPolynomial.pderiv s (MvPolynomial.pderiv t p)

/-- A letter without noise. -/
def IsOuter (s : Sym2 (Leg X X')) : Prop := ∀ a ∈ s, ∀ x, a ≠ Leg.noise x

open Classical in
/-- The expectation of a polynomial: `exp(Δ_C/2) p` at `Z = 0`. -/
noncomputable def polyMean (n : ℕ) (C : X → X → ℝ) (p : MvPolynomial (Sym2 (Leg X X')) ℝ) :
    MvPolynomial (Sym2 (Leg X X')) ℝ :=
  MvPolynomial.aeval (fun s => if IsOuter s then MvPolynomial.X s else 0)
    (∑ k ∈ Finset.range (p.totalDegree + 1), ((k.factorial : ℝ)⁻¹) • (gramHeat n C)^[k] p)

/-- The Gaussian expectation `𝔼`, monomial by monomial. -/
noncomputable def gramMean (n : ℕ) (C : X → X → ℝ) (F : Gram X X') : Gram X X' :=
  gramSum fun m : Sym2 (Leg X X') →₀ ℕ =>
    MvPowerSeries.coeff m F • (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')

/-- Absolute summability of the Wick sum over input monomials. -/
def Gram.HasMean (n : ℕ) (C : X → X → ℝ) (F : Gram X X') : Prop :=
  Gram.SummableFamily fun m : Sym2 (Leg X X') →₀ ℕ =>
    MvPowerSeries.coeff m F • (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')

/-- All three Wick sums used in a covariance converge absolutely. -/
def Gram.HasCov (n : ℕ) (C : X → X → ℝ) (F H : Gram X X') : Prop :=
  F.HasMean n C ∧ H.HasMean n C ∧ (F * H).HasMean n C

/-- The covariance of two series. Pairings without a leg between the factors cancel. -/
noncomputable def gramCov (n : ℕ) (C : X → X → ℝ) (F F' : Gram X X') : Gram X X' :=
  gramMean n C (F * F') - gramMean n C F * gramMean n C F'

/-! ### Values and norms -/

/-- The value of a letter at given vectors. -/
noncomputable def letterEval {n : ℕ} (φ : Leg X X' → Amb n) (s : Sym2 (Leg X X')) : ℝ :=
  s.lift ⟨fun a b => inner ℝ (φ a) (φ b), fun _ _ => real_inner_comm _ _⟩

/-- The value of a series at given vectors, where it converges absolutely. -/
noncomputable def Gram.eval {n : ℕ} (F : Gram X X') (φ : Leg X X' → Amb n) : ℝ :=
  ∑' m : Sym2 (Leg X X') →₀ ℕ, MvPowerSeries.coeff m F * m.prod fun s k => letterEval φ s ^ k

/-- The vectors at a pole `e`, for an output field `v` and noise `Z`. -/
def legValue {n : ℕ} (e : Amb n) (v : X' → Amb n) (Z : X → Amb n) : Leg X X' → Amb n
  | .pole => e
  | .out Y => v Y
  | .noise x => Z x

/-- The weight of a letter for a weight of the legs. -/
def letterWeight (ω : Leg X X' → ℝ) (s : Sym2 (Leg X X')) : ℝ :=
  s.lift ⟨fun a b => ω a * ω b, fun _ _ => mul_comm _ _⟩

/-- `∑_m |F_m| ∏ ω ≤ N`: the weighted absolute norm of a series is at most `N`. -/
def Gram.NormLe (F : Gram X X') (ω : Leg X X' → ℝ) (N : ℝ) : Prop :=
  (∀ a, 0 ≤ ω a) ∧
    ∀ S : Finset (Sym2 (Leg X X') →₀ ℕ),
      ∑ m ∈ S, |MvPowerSeries.coeff m F| * m.prod (fun s k => letterWeight ω s ^ k) ≤ N

end SigmaModel

