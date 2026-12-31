module

public import Phi44Eps.Defs.S5.Moments

/-!
# Finite ferromagnets in an arbitrary field: Lemmas 5.5, 5.6 and the inequality GHS

Paper `paper/phi44eps.tex`, lines 907–962, for `ferroLaw g b J h` on an arbitrary finite set `X`, with `h : X → ℝ` of any sign. They apply to finite sets of sites and to
tori. On `ℤ³` the same properties hold for the laws `E_{R,h}`: `ArbitraryFieldLattice.Stmt` in `LimitStatements.lean`.

The four parts of Lemma 5.5 are properties of a pair of laws, `μ = E_h` and `μ₀ = E_0`, written once for a law on any set of sites:
* `PositivelyCorrelated μ` (i), `CovarianceDominated μ μ₀` (ii), `LipschitzCovarianceBound μ` (iii), `SubgaussianBy μ μ₀` (iv), `ThirdCumulantBound μ μ₀` (Lemma 5.6).
Functions of the spins depend on finitely many of them (line 1058): the finite set is `s`, and for a finite `X` one takes `s = univ`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps

section Law

variable {X : Type*}

/-- `F` is a function of the spins in the finite set `s`. -/
def DependsOnSpins (s : Finset X) (F : (X → ℝ) → ℝ) : Prop := ∀ φ φ' : X → ℝ, (∀ x ∈ s, φ x = φ' x) → F φ = F φ'

/-- Lemma 5.5(i) (line 917): "If `F₁, F₂ ∈ L²(E_h)` are continuous and nondecreasing in every spin, then `cov_h(F₁,F₂) ≥ 0`", for functions of finitely many spins. -/
def PositivelyCorrelated (μ : Measure (X → ℝ)) : Prop :=
  ∀ (s : Finset X) (F₁ F₂ : (X → ℝ) → ℝ), DependsOnSpins s F₁ → DependsOnSpins s F₂ → Continuous F₁ → Continuous F₂ → Monotone F₁ → Monotone F₂ →
    MemLp F₁ 2 μ → MemLp F₂ 2 μ → 0 ≤ cov[F₁, F₂; μ]

/-- Lemma 5.5(ii) (line 918): `0 ≤ G(h)(x,y) ≤ G(0)(x,y)` for all `x` and `y`, with `G(h)` the covariance matrix of `μ` and `G(0)(x,y) = E_0[φ(x)φ(y)]`. -/
def CovarianceDominated (μ μ₀ : Measure (X → ℝ)) : Prop := ∀ x y : X, 0 ≤ fieldCov μ x y ∧ fieldCov μ x y ≤ pairMoment μ₀ x y

/-- Lemma 5.5(iii) (line 919): if `|F_i(φ) - F_i(φ')| ≤ ⟨ℓ_i, |φ - φ'|⟩` for `i = 1, 2` and all `φ, φ'`, then `|cov_h(F₁,F₂)| ≤ ⟨ℓ₁, G(h) ℓ₂⟩`, for `ℓ_i` with
support in the finite set `s`. The hypothesis makes `F_i` a continuous function of the spins in `s` of at most linear growth, so it is in `L²`. -/
def LipschitzCovarianceBound (μ : Measure (X → ℝ)) : Prop :=
  ∀ (s : Finset X) (F₁ F₂ : (X → ℝ) → ℝ) (l₁ l₂ : X → ℝ),
    (∀ φ φ', |F₁ φ - F₁ φ'| ≤ ∑ x ∈ s, l₁ x * |φ x - φ' x|) → (∀ φ φ', |F₂ φ - F₂ φ'| ≤ ∑ x ∈ s, l₂ x * |φ x - φ' x|) →
    MemLp F₁ 2 μ ∧ MemLp F₂ 2 μ ∧ |cov[F₁, F₂; μ]| ≤ ∑ x ∈ s, ∑ y ∈ s, l₁ x * fieldCov μ x y * l₂ y

/-- Lemma 5.5(iv) (line 920): `E_h[exp⟨f, φ - m(h)⟩] ≤ exp(½⟨|f|, G(0)|f|⟩)` for every `f` with support in the finite set `s`. -/
def SubgaussianBy (μ μ₀ : Measure (X → ℝ)) : Prop :=
  ∀ (s : Finset X) (f : X → ℝ), ∫ φ, Real.exp (∑ x ∈ s, f x * (φ x - fieldMean μ x)) ∂μ ≤ Real.exp (absQuadratic μ₀ s f / 2)

/-- Lemma 5.6 (e.ferro.third, line 936): for `f₁, f₂, f₃ ≥ 0` with support in `s` and `f = f₁ + f₂`,
`|cum_h(⟨f₁,φ⟩,⟨f₂,φ⟩,⟨f₃,φ⟩)| ≤ 2 exp(½⟨f,G(0)f⟩) ⟨f₃,G(0)f⟩`. -/
def ThirdCumulantBound (μ μ₀ : Measure (X → ℝ)) : Prop :=
  ∀ (s : Finset X) (f₁ f₂ f₃ : X → ℝ), (∀ x, 0 ≤ f₁ x) → (∀ x, 0 ≤ f₂ x) → (∀ x, 0 ≤ f₃ x) →
    |jointCumulant μ ![linearSum s f₁, linearSum s f₂, linearSum s f₃]| ≤
      2 * Real.exp ((∑ x ∈ s, ∑ y ∈ s, (f₁ x + f₂ x) * pairMoment μ₀ x y * (f₁ y + f₂ y)) / 2) *
        ∑ x ∈ s, ∑ y ∈ s, f₃ x * pairMoment μ₀ x y * (f₁ y + f₂ y)

end Law

/-! ### Lemma 5.5 -/

/-- **Lemma 5.5(i)** (`l.ferro.field`, line 913; the inequality FKG). "Consider a finite ferromagnet in a field `h ∈ ℝ^Λ` with arbitrary signs. (i) If `F₁, F₂ ∈ L²(E_h)` are
continuous and nondecreasing in every spin, then `cov_h(F₁,F₂) ≥ 0`." On a finite set of sites every function depends on finitely many spins. -/
def ArbitraryField.partMonotone.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), IsFerroParam g b → IsFerromagnetic J →
    HasExpMoments (ferroLaw g b J h) ∧ PositivelyCorrelated (ferroLaw g b J h)

/-- **Lemma 5.5(ii)** (`l.ferro.field`, line 913; the upper bound for signs is the inequality of Ding, Song and Sun). "`0 ≤ G(h)(x,y) ≤ G(0)(x,y)` for all `x` and `y`." -/
def ArbitraryField.partCovariance.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), IsFerroParam g b → IsFerromagnetic J →
    HasExpMoments (ferroLaw g b J h) ∧ HasExpMoments (ferroLaw g b J 0) ∧ CovarianceDominated (ferroLaw g b J h) (ferroLaw g b J 0)

/-- **Lemma 5.5(iii)** (`l.ferro.field`, line 913). "If `|F_i(φ) - F_i(φ')| ≤ ⟨ℓ_i, |φ - φ'|⟩` for `i = 1,2` and all `φ, φ'`, then `|cov_h(F₁,F₂)| ≤ ⟨ℓ₁, G(h) ℓ₂⟩`." -/
def ArbitraryField.partLipschitz.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), IsFerroParam g b → IsFerromagnetic J →
    HasExpMoments (ferroLaw g b J h) ∧ LipschitzCovarianceBound (ferroLaw g b J h)

/-- **Lemma 5.5(iv)** (`l.ferro.field`, line 913). "`E_h[exp⟨f, φ - m(h)⟩] ≤ exp(½⟨|f|, G(0)|f|⟩)` for every `f ∈ ℝ^Λ`." -/
def ArbitraryField.partExponential.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), IsFerroParam g b → IsFerromagnetic J →
    HasExpMoments (ferroLaw g b J h) ∧ HasExpMoments (ferroLaw g b J 0) ∧ SubgaussianBy (ferroLaw g b J h) (ferroLaw g b J 0)

/-- **The mean and the covariance as derivatives in the field** (unnumbered fact, lines 201, 929 and 950; the source derivative of the mean is the covariance matrix). For every
`h` and `f` the function `t ↦ E_{h+tf}[φ(x)]` has at `t = 0` the derivative `∑_y G(h)(x,y) f(y)`, and `t ↦ G(h+tf)(x,y)` has the derivative
`cum_h(φ(x), φ(y), ⟨f,φ⟩)`. It holds for every symmetric `J`. With Lemma 5.5(ii) it gives `|m(h') - m(h)| ≤ G(0)|h' - h|`. -/
def FieldDerivatives.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h f : X → ℝ), IsFerroParam g b → J.IsSymm →
    HasExpMoments (ferroLaw g b J h) ∧
    (∀ x, HasDerivAt (fun t : ℝ => fieldMean (ferroLaw g b J (h + t • f)) x) (∑ y, fieldCov (ferroLaw g b J h) x y * f y) 0) ∧
    ∀ x y, HasDerivAt (fun t : ℝ => fieldCov (ferroLaw g b J (h + t • f)) x y)
      (jointCumulant (ferroLaw g b J h) ![fun φ => φ x, fun φ => φ y, linearSum univ f]) 0

/-! ### Lemma 5.6 -/

/-- **Lemma 5.6** (`l.ferro.third`, line 932; third cumulants in an arbitrary field). Paper: "Consider a finite ferromagnet in a field `h ∈ ℝ^Λ`. Let `f₁, f₂, f₃ ∈ [0,∞)^Λ`
and `f = f₁ + f₂`. Then `|cum_h(⟨f₁,φ⟩,⟨f₂,φ⟩,⟨f₃,φ⟩)| ≤ 2 exp(½⟨f,G(0)f⟩) ⟨f₃,G(0)f⟩`." -/
def ThirdCumulantInField.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), IsFerroParam g b → IsFerromagnetic J →
    HasExpMoments (ferroLaw g b J h) ∧ HasExpMoments (ferroLaw g b J 0) ∧ ThirdCumulantBound (ferroLaw g b J h) (ferroLaw g b J 0)

/-! ### Nonnegative fields -/

/-- **Nonnegative fields** (unnumbered fact, line 958). Paper: "If `h ≥ 0`, then the field is a coupling to one more spin with a fixed sign. So `E_h[φ_I]` and
`cov_h(φ_I, φ_{I'})` are nonnegative, and the moments increase with the interaction and with `h`." The last claim is stated for `b`, `J` and `h` together. -/
def NonnegativeField.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), IsFerroParam g b → IsFerromagnetic J → (∀ x, 0 ≤ h x) →
    HasExpMoments (ferroLaw g b J h) ∧ GriffithsInequalities (ferroLaw g b J h) ∧
    ∀ (b' : ℝ) (J' : Matrix X X ℝ) (h' : X → ℝ), IsFerromagnetic J' → b ≤ b' → (∀ x y, J x y ≤ J' x y) → (∀ x, h x ≤ h' x) →
      ∀ (m : ℕ) (x : Fin m → X), spinMoment (ferroLaw g b J h) univ x ≤ spinMoment (ferroLaw g b' J' h') univ x

/-- **The inequality of Griffiths, Hurst and Sherman** (e.ferro.ghs, line 960, unnumbered fact): `G(h')(x,y) ≤ G(h)(x,y)` if `0 ≤ h ≤ h'`. -/
def GriffithsHurstSherman.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h h' : X → ℝ), IsFerroParam g b → IsFerromagnetic J → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ h' x) →
    HasExpMoments (ferroLaw g b J h) ∧ HasExpMoments (ferroLaw g b J h') ∧
    ∀ x y, fieldCov (ferroLaw g b J h') x y ≤ fieldCov (ferroLaw g b J h) x y

/-! ### Checks -/

/-- On a finite set every function depends on finitely many spins. -/
theorem dependsOnSpins_univ {X : Type*} [Fintype X] (F : (X → ℝ) → ℝ) : DependsOnSpins univ F :=
  fun _ _ h => congrArg F (funext fun x => h x (mem_univ x))

end Phi44Eps
