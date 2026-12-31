module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Markov bounds and the lower semicontinuity of moments used in
Step 2 of the proof of Theorem 11.1. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.LimitExistenceProof

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

public theorem eventually_lintegral_le {X : ∀ n, Ω n → ℝ≥0∞}
    {B D : ℝ} (h : limsup (fun n => eLpNorm (X n) 1 (P n)) atTop ≤ ENNReal.ofReal B)
    (hB : 0 ≤ B) (hD : B < D) :
    ∀ᶠ n in atTop, (∫⁻ ω, X n ω ∂P n) ≤ ENNReal.ofReal D := by
  have he := eventually_lt_of_limsup_lt (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (hB.trans_lt hD)).2 hD))
  filter_upwards [he] with n hn
  exact (lintegral_enorm_le_eLpNorm_one (f := X n)).trans hn.le

public theorem measure_le_of_lintegral_le {A : Type} [MeasurableSpace A] {μ : Measure A}
    {X : A → ℝ≥0∞} (hm : AEMeasurable X μ) {S : Set A} {u : ℝ} (hu : 0 < u)
    {ε : ℝ≥0∞} (hX : ∀ ω ∈ S, ENNReal.ofReal u ≤ X ω)
    (h : ∫⁻ ω, X ω ∂μ ≤ ENNReal.ofReal u * ε) :
    μ S ≤ ε := by
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top).1
  rw [mul_comm (μ S), mul_comm ε]
  exact (mul_le_mul_right (measure_mono hX) _).trans
    ((mul_meas_ge_le_lintegral₀ hm _).trans h)

public theorem eventually_tail_le {X : ∀ n, Ω n → ℝ≥0∞} {B u : ℝ} {ε : ℝ≥0∞}
    (hu : 0 < u) (hε : ENNReal.ofReal B < ENNReal.ofReal u * ε)
    (hm : ∀ᶠ n in atTop, MemLp (X n) 1 (P n))
    (h : limsup (fun n => eLpNorm (X n) 1 (P n)) atTop ≤ ENNReal.ofReal B)
    {A : ∀ n, Set (Ω n)} (hA : ∀ᶠ n in atTop, ∀ ω ∈ A n, ENNReal.ofReal u ≤ X n ω) :
    ∀ᶠ n in atTop, P n (A n) ≤ ε := by
  have he := eventually_lt_of_limsup_lt (h.trans_lt hε)
  filter_upwards [he, hm, hA] with n hn hmn hAn
  exact measure_le_of_lintegral_le hmn.aemeasurable hu hAn
    ((lintegral_enorm_le_eLpNorm_one (f := X n)).trans hn.le)

public theorem limit_moment_le {E A : Type} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → E} {Y : A → E} (hXY : TendstoInDistribution X atTop Y P Q)
    {g : E → ℝ} (hg : Continuous g) (hg₀ : ∀ z, 0 ≤ g z)
    {B : ℝ≥0∞} (hB : ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (g (X n ω)) ∂P n) ≤ B) :
    (∫⁻ ω, ENNReal.ofReal (g (Y ω)) ∂Q) ≤ B := by
  have hm : Measurable (fun z => ENNReal.ofReal (g z)) :=
    ENNReal.measurable_ofReal.comp hg.measurable
  rw [← lintegral_map' hm.aemeasurable hXY.aemeasurable_limit]
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hg hg₀
    (fun U hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hXY.tendsto hU)).trans ?_
  apply liminf_le_of_le
  · exact ⟨0, Filter.Eventually.of_forall fun _ => bot_le⟩
  · intro b hb
    obtain ⟨n, hn, hn'⟩ := (hb.and hB).exists
    change b ≤ (∫⁻ z, ENNReal.ofReal (g z) ∂(P n).map (X n)) at hn
    rw [lintegral_map' hm.aemeasurable (hXY.forall_aemeasurable n)] at hn
    exact hn.trans hn'

public theorem lintegral_rpow_le_of_eLpNorm_le {A : Type} [MeasurableSpace A] {μ : Measure A}
    {X : A → ℝ≥0∞} {p : ℝ} (hp : 0 < p) (hX : MemLp X (ENNReal.ofReal p) μ)
    {B : ℝ≥0∞} (hB : eLpNorm X (ENNReal.ofReal p) μ ≤ B) :
    (∫⁻ ω, X ω ^ p ∂μ) ≤ B ^ p := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hB
  calc
    _ = eLpNorm' X p μ ^ p := lintegral_rpow_enorm_eq_rpow_eLpNorm' hp
    _ ≤ _ := ENNReal.rpow_le_rpow hB hp.le

end KPZ.LimitExistenceProof
