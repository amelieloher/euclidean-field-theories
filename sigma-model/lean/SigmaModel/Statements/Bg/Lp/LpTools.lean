module

public import SigmaModel.Statements.Bg.Lp.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# b.lp-tools

`e.cost.higher` (L4776–L4787) and `t.cost.trace/i` (L5102–L5107, L5123–L5140)
supply the two endpoint moments for interpolation. The first endpoint can be one.
`x.s1213.norm` (L4923–L4926) uses duality on the exterior law for the squared
conditional norm, whose measurability is supplied by the conditional forms.
`l.spin.errors/ii` (L3593–L3602) and `e.mob.average` (L5222–L5236) supply the
tested divergence identity and the moments of its error, fields and derivatives.

`e.cost.higher`, `l.cost.labels/i`, `l.cost.labels/ii`, `l.cost.path/i` and
`p.mob.direction/i,ii` use finite Hölder, sum Minkowski and conditional Jensen at
L4776–L4782, L4820–L4823, L4849–L4865, L4884–L4892, L5074–L5079, L5301–L5305
and L5324–L5345. Use `ENNReal.lintegral_prod_norm_pow_le`, `eLpNorm_sum_le`,
`ConvexOn.map_condExp_le` and `eLpNorm_condExp_le_eLpNorm` for these.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BigOperators

namespace SigmaModel.Bg.LpTools

/-- The interpolation parameter is an input, including its two endpoints. -/
def Interpolation : Prop :=
  ∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] (μ : Measure Ω)
    (f : Ω → E) (r p s θ : ℝ), 1 ≤ r → r ≤ p → p ≤ s →
    0 ≤ θ → θ ≤ 1 → p⁻¹ = θ / r + (1 - θ) / s →
    MemLp f (ENNReal.ofReal r) μ → MemLp f (ENNReal.ofReal s) μ →
    MemLp f (ENNReal.ofReal p) μ ∧
      lpNorm f (ENNReal.ofReal p) μ ≤
        lpNorm f (ENNReal.ofReal r) μ ^ θ * lpNorm f (ENNReal.ofReal s) μ ^ (1 - θ)

/-- Minkowski for the square length of a finite family. The exponent is an input. -/
def SquareMinkowski : Prop :=
  ∀ (Ω ι E : Type) [MeasurableSpace Ω] [Fintype ι] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ) (f : ι → Ω → E), 2 ≤ p →
    (∀ i, MemLp (f i) (ENNReal.ofReal p) μ) →
    let length := fun ω => Real.sqrt (∑ i, ‖f i ω‖ ^ 2)
    MemLp length (ENNReal.ofReal p) μ ∧
      lpNorm length (ENNReal.ofReal p) μ ^ 2 ≤ ∑ i, lpNorm (f i) (ENNReal.ofReal p) μ ^ 2

/-- Duality on the space of the exterior spins with a nonnegative test of norm at most one.
Taking that space as the domain makes the attaining weight exterior-measurable.
The conjugate exponent is determined by `p`. -/
def PositiveDuality : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ) (f : Ω → ℝ),
    1 < p → Measurable f → (∀ᵐ ω ∂μ, 0 ≤ f ω) → MemLp f (ENNReal.ofReal p) μ →
    let q := p / (p - 1)
    (∀ w : Ω → ℝ, MemLp w (ENNReal.ofReal q) μ →
      (∀ᵐ ω ∂μ, 0 ≤ w ω) → lpNorm w (ENNReal.ofReal q) μ ≤ 1 →
      Integrable (fun ω => w ω * f ω) μ ∧ (∫ ω, w ω * f ω ∂μ) ≤ lpNorm f (ENNReal.ofReal p) μ) ∧
    ∃ w : Ω → ℝ, Measurable w ∧ (∀ ω, 0 ≤ w ω) ∧
      MemLp w (ENNReal.ofReal q) μ ∧ lpNorm w (ENNReal.ofReal q) μ ≤ 1 ∧
      (∫ ω, w ω * f ω ∂μ) = lpNorm f (ENNReal.ofReal p) μ

/-- Hölder and the quadratic bound after testing the real divergence equation.
The derivative of the test contributes `p - 1`. -/
def TestedDivergence : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (p : ℝ) (f error : Ω → ℝ) (u df : ι → Ω → ℝ), 2 ≤ p →
    MemLp f (ENNReal.ofReal p) μ → MemLp error (ENNReal.ofReal p) μ →
    (∀ i, MemLp (u i) (ENNReal.ofReal p) μ) →
    (∀ i, MemLp (df i) (ENNReal.ofReal p) μ) →
    (∫ ω, |f ω| ^ p ∂μ) =
      (p - 1) * (∑ i, ∫ ω, |f ω| ^ (p - 2) * (u i ω * df i ω) ∂μ) +
      (∫ ω, (f ω * |f ω| ^ (p - 2)) * error ω ∂μ) →
    lpNorm f (ENNReal.ofReal p) μ ≤
      Real.sqrt ((p - 1) * ∑ i,
        lpNorm (u i) (ENNReal.ofReal p) μ * lpNorm (df i) (ENNReal.ofReal p) μ) +
        lpNorm error (ENNReal.ofReal p) μ

/-- Jensen for a Markov kernel. -/
def KernelJensen : Prop :=
  ∀ (X Y E : Type) [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) (κ : Kernel X Y) [IsMarkovKernel κ] (p : ℝ) (f : Y → E),
    1 ≤ p → MemLp f (ENNReal.ofReal p) (μ.bind κ) →
    (∀ᵐ x ∂μ, MemLp f (ENNReal.ofReal p) (κ x)) ∧
      MemLp (fun x => ∫ y, f y ∂κ x) (ENNReal.ofReal p) μ ∧
      lpNorm (fun x => ∫ y, f y ∂κ x) (ENNReal.ofReal p) μ ≤
        lpNorm f (ENNReal.ofReal p) (μ.bind κ)

/-- Hölder with finitely many factors in the norms of this package. -/
def HolderProduct : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ι) (p : ι → ℝ) (r : ℝ)
    (f : ι → Ω → ℝ), 0 < r → (∀ i ∈ s, 0 < p i) → (∑ i ∈ s, (p i)⁻¹) = r⁻¹ →
    (∀ i ∈ s, MemLp (f i) (ENNReal.ofReal (p i)) μ) →
    MemLp (fun ω => ∏ i ∈ s, f i ω) (ENNReal.ofReal r) μ ∧
      lpNorm (fun ω => ∏ i ∈ s, f i ω) (ENNReal.ofReal r) μ ≤
        ∏ i ∈ s, lpNorm (f i) (ENNReal.ofReal (p i)) μ

def Stmt : Prop :=
  Interpolation ∧ SquareMinkowski ∧ PositiveDuality ∧ TestedDivergence ∧ KernelJensen ∧ HolderProduct

end SigmaModel.Bg.LpTools
