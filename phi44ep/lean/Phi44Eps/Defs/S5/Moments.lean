module

public import Phi44Eps.Defs.Core.FreeState
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Vocabulary of Section 5: parameters, moments, and the correlation inequalities as properties of a law

Paper `paper/phi44eps.tex`, lines 742–794. Everything here is a literal formula, for a law `μ` of a field `φ : X → ℝ` on any set `X` of sites. So the same formula is
read for a finite ferromagnet, for a torus and for the free state on `ℤ³` ("the results of Sections 5.2 and 5.3 hold for it", line 983).

* `IsFerroParam g b`: `0 < g ≤ ∞`, and `b > 0` in the Ising model (lines 155, 160, 744–748).
* `IncreasesWithInteraction g F`: line 756.
* `HasExpMoments μ`: `μ` is a probability measure with all exponential moments. It makes every moment, covariance and cumulant below a convergent integral (rule J).
* `spinMoment μ s x = E[∏_{i ∈ s} φ(x_i)]`, `pairMoment μ x y = E[φ(x)φ(y)]`, `linearSum s f φ = ∑_{x ∈ s} f(x) φ(x)`.
* `GriffithsInequalities`, `CovarianceBound`, `NewmanInequality`, `GaussianMomentBounds`, `LebowitzInequality`: the displays of Lemma 5.1.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps

/-- The parameters of the paper: `0 < g ≤ ∞`, and `b > 0` if `g = ∞` (lines 155, 160, 744–748). For `g < ∞` the number `b` is not read by the laws. -/
def IsFerroParam (g : ℝ≥0∞) (b : ℝ) : Prop := 0 < g ∧ (g = ⊤ → 0 < b)

/-- "We say that a quantity *increases with the interaction* if it does not decrease when `b` or an entry of `J`, on the diagonal or off it, is raised" (line 756). The
quantity is a function of `b` and of the matrix `J` of a ferromagnet, at fixed `g`; to raise the entries one after the other or together is the same. For `g < ∞` the
laws do not read `b`. -/
def IncreasesWithInteraction {X : Type*} (g : ℝ≥0∞) (F : ℝ → Matrix X X ℝ → ℝ) : Prop :=
  ∀ (b b' : ℝ) (J J' : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J → IsFerromagnetic J' → b ≤ b' → (∀ x y, J x y ≤ J' x y) → F b J ≤ F b' J'

section Law

variable {X : Type*}

/-- A probability measure under which `exp(C ∑_{x ∈ s} |φ(x)|)` is integrable for every finite set `s` of sites and every `C`. In particular all moments exist. -/
def HasExpMoments (μ : Measure (X → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (s : Finset X) (C : ℝ), Integrable (fun φ : X → ℝ => Real.exp (C * ∑ x ∈ s, |φ x|)) μ

/-- `E[∏_{i ∈ s} φ(x_i)]`, the moment `E[φ_I]` of the family `I = (x_i)_{i ∈ s}` of sites, which need not be distinct (line 770). -/
def spinMoment {ι : Type*} (μ : Measure (X → ℝ)) (s : Finset ι) (x : ι → X) : ℝ := ∫ φ, ∏ i ∈ s, φ (x i) ∂μ

/-- `E[φ(x)φ(y)]`; at zero field this is the paper's `G(x,y)` (line 770). -/
def pairMoment (μ : Measure (X → ℝ)) (x y : X) : ℝ := ∫ φ, φ x * φ y ∂μ

/-- `⟨f,φ⟩ = ∑_{x ∈ s} f(x) φ(x)` for a function `f` with support in the finite set `s`. -/
def linearSum (s : Finset X) (f φ : X → ℝ) : ℝ := ∑ x ∈ s, f x * φ x

/-- `⟨|f|, G|f|⟩` for a function `f` with support in `s`, with `G(x,y) = E[φ(x)φ(y)]`. -/
def absQuadratic (μ : Measure (X → ℝ)) (s : Finset X) (f : X → ℝ) : ℝ := ∑ x ∈ s, ∑ y ∈ s, |f x| * pairMoment μ x y * |f y|

/-- The moments and the covariances of products of spins are nonnegative (Lemma 5.1, line 782, and the lower bound in e.ferro.cov, line 784). -/
def GriffithsInequalities (μ : Measure (X → ℝ)) : Prop :=
  ∀ (m n : ℕ) (x : Fin m → X) (y : Fin n → X),
    0 ≤ spinMoment μ univ x ∧
    0 ≤ cov[fun φ => ∏ i, φ (x i), fun φ => ∏ j, φ (y j); μ]

/-- The upper bound in e.ferro.cov (line 784): `cov(φ_I, φ_{I'}) ≤ ∑_{i ∈ I} ∑_{j ∈ I'} G(x_i, x_j) E[φ_{I∖i} φ_{I'∖j}]`. -/
def CovarianceBound (μ : Measure (X → ℝ)) : Prop :=
  ∀ (m n : ℕ) (x : Fin m → X) (y : Fin n → X),
    cov[fun φ => ∏ i, φ (x i), fun φ => ∏ j, φ (y j); μ] ≤
      ∑ i, ∑ j, pairMoment μ (x i) (y j) * ∫ φ, (∏ i' ∈ univ.erase i, φ (x i')) * ∏ j' ∈ univ.erase j, φ (y j') ∂μ

/-- e.ferro.newman (line 786): `E[φ(z) φ_I] ≤ ∑_{i ∈ I} G(z, x_i) E[φ_{I∖i}]`. -/
def NewmanInequality (μ : Measure (X → ℝ)) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X) (z : X),
    ∫ φ, φ z * ∏ i, φ (x i) ∂μ ≤ ∑ i, pairMoment μ z (x i) * spinMoment μ (univ.erase i) x

/-- e.ferro.moments and e.ferro.gauss (lines 788, 790), for `f` with finite support (contained in `s`): `E[⟨f,φ⟩^{2k}] ≤ (2k-1)!! ⟨|f|,G|f|⟩^k` for `k ≥ 1`, and
`E[e^{⟨f,φ⟩}] ≤ exp(½⟨|f|,G|f|⟩)`. -/
def GaussianMomentBounds (μ : Measure (X → ℝ)) : Prop :=
  ∀ (s : Finset X) (f : X → ℝ),
    (∀ k : ℕ, 1 ≤ k → ∫ φ, linearSum s f φ ^ (2 * k) ∂μ ≤ Nat.doubleFactorial (2 * k - 1) * absQuadratic μ s f ^ k) ∧
    ∫ φ, Real.exp (linearSum s f φ) ∂μ ≤ Real.exp (absQuadratic μ s f / 2)

/-- e.ferro.leb (line 792): `0 ≤ -cum(φ(x₁),…,φ(x₄)) ≤ G(x₁,x₃)G(x₂,x₄) + G(x₁,x₄)G(x₂,x₃)`. The number in the middle is `V₂(x₁,…,x₄)` (e.Vn). Since `x` is
arbitrary, `V₂` is at most the sum of any two of the three products. -/
def LebowitzInequality (μ : Measure (X → ℝ)) : Prop :=
  ∀ x : Fin 4 → X, 0 ≤ signedCumulant μ x ∧
    signedCumulant μ x ≤ pairMoment μ (x 0) (x 2) * pairMoment μ (x 1) (x 3) + pairMoment μ (x 0) (x 3) * pairMoment μ (x 1) (x 2)

/-- All displays of Lemma 5.1 (line 780), except that the moments increase with the interaction. -/
structure CorrelationInequalitiesHold (μ : Measure (X → ℝ)) : Prop where
  expMoments : HasExpMoments μ
  griffiths : GriffithsInequalities μ
  covariance : CovarianceBound μ
  newman : NewmanInequality μ
  gaussian : GaussianMomentBounds μ
  lebowitz : LebowitzInequality μ

end Law

/-! ### Checks -/

/-- The two-point function of the core is `pairMoment` of the law. -/
theorem ferroTwoPoint_eq_pairMoment {X : Type*} [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (x y : X) :
    ferroTwoPoint g b J h x y = pairMoment (ferroLaw g b J h) x y := rfl

/-- `G(0,x)` is the two-point function of the core. -/
theorem twoPoint_eq_pairMoment {X : Type*} [Zero X] (μ : Measure (X → ℝ)) (x : X) : twoPoint μ x = pairMoment μ 0 x := rfl

theorem pairMoment_comm {X : Type*} (μ : Measure (X → ℝ)) (x y : X) : pairMoment μ x y = pairMoment μ y x := by
  simp [pairMoment, mul_comm]

/-- `E[φ(x₀)φ(x₁)]` is the moment of the family `(x₀, x₁)`. -/
theorem spinMoment_pair {X : Type*} (μ : Measure (X → ℝ)) (x : Fin 2 → X) : spinMoment μ univ x = pairMoment μ (x 0) (x 1) := by
  simp [spinMoment, pairMoment, Fin.prod_univ_two]

end Phi44Eps
