module

public import KPZ.Defs.ValueAlong
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- The conditional split after removal (Step 2 of the proof of Proposition 10.5).
The paper says that after the two removals the conditional density at a, given
the initial height, retained noise and position z at a', is proportional to
p_(a'−a)(z−x) exp(F₁(H_(a−1),x) + 𝔉ˡ_(a,a')(x,z)).
The transition kernel includes the heat factor and the exact middle mass
without taking a logarithm. Its normalized density is specified wherever the
denominator is finite and positive. The separate regional version makes
conditioning on just the retained information precise. Closed active intervals
can differ from the actual complement of the removals by null time slices.
The conditional identity allows tests of the full sample point, which implies
the identity for tests of the initial height and retained noise. -/
def SampledLawRemovedSplit.Stmt : Prop :=
  ∀ (η : Mollifier) (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (d v : ℝ), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
  ∀ (s a a' t b : ℝ), s < a - 1 → a + 2 ≤ a' → a' ≤ t → 0 < b →
  ∀ (y : Plane) (H : Ω → Height), Measurable H → (∀ᵐ ω ∂P, IsPeriodic l (H ω)) →
  ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    (∀ᵐ ω ∂P, ν ω = (maximiser (t + b - s) (H ω) y).prod (Measure.dirac y)) →
    let J := Set.Icc s (a - 1) ∪ Set.Icc (a + 1) (a' - 1) ∪ Set.Icc a' t
    let L := sampledLaw η d v P ξ J s (t + b) ν
    let later := fun q : Ω × Path => (q.1, q.2 a')
    let ρ := fun (q : Ω × Plane) (x : Plane) =>
      ENNReal.ofReal (Real.exp (smoothedHeight 1 (flow η d v ξ s (a - 1) (H q.1) q.1) x)) *
        transitionKernel η d v ξ (Set.Icc (a + 1) (a' - 1)) a a' x q.2 q.1
    let D := fun q => ∫⁻ x, ρ q x
    IsProbabilityMeasure L ∧
    ∃ (κ : Kernel (Ω × Plane) Plane)
      (κret : @Kernel (Ω × Plane) Plane ((MeasurableSpace.comap H inferInstance ⊔ noiseSigma ξ (J ×ˢ Set.univ)).prod inferInstance) inferInstance),
      IsMarkovKernel κ ∧ IsMarkovKernel κret ∧
      (∀ q, 0 < D q → D q < ⊤ → κ q = (D q)⁻¹ • volume.withDensity (ρ q)) ∧
      (∀ᵐ q ∂L.map later, 0 < D q ∧ D q < ⊤ ∧ κret q = κ q) ∧
      ∀ (A : Set Plane) (E : Set (Ω × Plane)), MeasurableSet A → MeasurableSet E →
        L {q | later q ∈ E ∧ q.2 a ∈ A} =
          ∫⁻ q in later ⁻¹' E, κ (later q) A ∂L

/-- The last free segment
(Step 7 of the proof of Lemma 8.11 and Step 1 of the proof of Proposition 10.5).
Given the initial field and noise the position at the last active time t has
law m_b^y(H_t), followed by an unweighted bridge to y. The clamped segment
is taken as a path on ℝ, including at the zero active duration s=t. -/
def SampledLawFreeEnd.Stmt : Prop :=
  ∀ (η : Mollifier) (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (d v : ℝ), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
  ∀ (s t b : ℝ), s ≤ t → 0 < b → ∀ (y : Plane) (H : Ω → Height),
    Measurable H → (∀ᵐ ω ∂P, IsPeriodic l (H ω)) →
  ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    (∀ᵐ ω ∂P, ν ω = (maximiser (t + b - s) (H ω) y).prod (Measure.dirac y)) →
    ∃ κ : Kernel Ω Path, IsMarkovKernel κ ∧
      (∀ᵐ ω ∂P, ∀ A : Set Path, MeasurableSet A →
        κ ω A = ∫⁻ z, bridge t (t + b) z y A ∂maximiser b (flow η d v ξ s t (H ω) ω) y) ∧
      (sampledLaw η d v P ξ (Set.Icc s t) s (t + b) ν).map
        (fun q : Ω × Path => (q.1, Path.clamp t (t + b) q.2)) = P ⊗ₘ κ

end KPZ.Foundations
