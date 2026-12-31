module

public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# b.tv

Users u.s16.replace, u.s16.sides, l.count.bands at L303,
L7295–L7308 and L7320–L7342. The probability convention has maximum one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

universe u v

namespace SigmaModel.Bg

/-- Total variation distance in the convention of L303. For probability laws each
difference is finite and equals the corresponding absolute difference on the larger side. -/
noncomputable def tv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ A : Set X, ⨆ _ : MeasurableSet A, (μ A - ν A) + (ν A - μ A)

/-- The density L¹ error. Truncated subtraction gives the absolute difference
when the densities are finite almost everywhere, as ensured by their finite masses. -/
noncomputable def densityL1 {X : Type*} [MeasurableSpace X]
    (base : Measure X) (f g : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, (f x - g x) + (g x - f x) ∂base

/-- TV gives a distance bounded by one, contracts under measurable restrictions,
and obeys the product estimate used to replace the two original marginals at L7340. -/
def TotalVariation.Stmt : Prop :=
  ∀ (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν ξ : ProbabilityMeasure X) (μ' ν' : ProbabilityMeasure Y),
    tv (X := X) μ ν ≤ 1 ∧ (tv (X := X) μ ν = 0 ↔ μ = ν) ∧
    tv (X := X) μ ν = tv (X := X) ν μ ∧
    tv (X := X) μ ξ ≤ tv (X := X) μ ν + tv (X := X) ν ξ ∧
    (∀ f : X → Y, Measurable f → tv (X := Y) (μ.map f) (ν.map f) ≤ tv (X := X) μ ν) ∧
    tv ((μ : Measure X).prod (μ' : Measure Y)) ((ν : Measure X).prod (ν' : Measure Y)) ≤
      tv (X := X) μ ν + tv (X := Y) μ' ν'

/-- The half-L¹ formula and the precise normalization loss used at L7297–L7303.
The replacement already has mass one; the original density has positive finite
partition function. At L7340 this also gives TV bounded by the unnormalized L¹ error. -/
def TotalVariationDensity.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (base : Measure X) [SigmaFinite base]
    (f g : X → ℝ≥0∞), Measurable f → Measurable g →
    ∀ m : ℝ≥0∞, (∫⁻ x, f x ∂base) = m → m ≠ 0 → m ≠ ∞ → (∫⁻ x, g x ∂base) = 1 →
      (m = 1 → tv (base.withDensity f) (base.withDensity g) = densityL1 base f g / 2) ∧
      tv (normalize (base.withDensity f)) (base.withDensity g) ≤
        (densityL1 base f g + ((m - 1) + (1 - m))) / 2 ∧
      tv (normalize (base.withDensity f)) (base.withDensity g) ≤ densityL1 base f g

/-- TV-Cauchy finite restrictions have a probability limit in TV. The Cauchy premise
at L7307 is the summable bound obtained by doubling the side. -/
def TotalVariationComplete.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ : ℕ → ProbabilityMeasure X),
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i j, N ≤ i → N ≤ j → tv (X := X) (μ i) (μ j) ≤ ε) →
    ∃ ν : ProbabilityMeasure X,
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i, N ≤ i → tv (X := X) (μ i) ν ≤ ε

/-- Total variation from real bounds on events (L303, L7295-L7308), and its action on bounded tests (L7656-L7661).
The factor `2 M` belongs to the convention with maximum one. -/
def TotalVariationReal.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ ν : ProbabilityMeasure X) (δ : ℝ), 0 ≤ δ →
    (tv (X := X) μ ν ≤ ENNReal.ofReal δ ↔
      ∀ A : Set X, MeasurableSet A → |(μ : Measure X).real A - (ν : Measure X).real A| ≤ δ) ∧
    (tv (X := X) μ ν ≤ ENNReal.ofReal δ →
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) (M : ℝ),
        StronglyMeasurable f → (∀ x, ‖f x‖ ≤ M) →
        ‖(∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)‖ ≤ 2 * M * δ)

/-- `densityL1` for real densities (L7297-L7303). -/
def DensityL1Real.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (base : Measure X) (f g : X → ℝ),
    Integrable f base → Integrable g base → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    densityL1 base (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (g x)) =
      ENNReal.ofReal (∫ x, |f x - g x| ∂base)

/-- Finitely many independent blocks (L3826-L3843). -/
def TotalVariationPi.Stmt : Prop :=
  ∀ (ι : Type u) [Fintype ι] (X : ι → Type v) [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, ProbabilityMeasure (X i)),
    tv (Measure.pi fun i => (μ i : Measure (X i))) (Measure.pi fun i => (ν i : Measure (X i))) ≤
      ∑ i, tv (X := X i) (μ i) (ν i)

end SigmaModel.Bg
