module

public import SigmaModel.Proofs.Spin.Covariance.WindowMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import SigmaModel.Proofs.Spin.Prediction.Tail

/-! L3693–L3698. Average the chart expansion over the actual coarse law,
using a sixth moment and the probability of the excluded outputs. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory SpinPredictionBounds
open scoped ENNReal

/-- Integrating a pointwise covariance estimate with a bad-event convention. -/
theorem average_near_error {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q W : Ω → ℝ) (bad : Set Ω)
    (hbad : MeasurableSet bad) (hQ : Integrable Q μ) (hW : Integrable W μ)
    (T ε a b k lead : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hW₀ : ∀ v, 0 ≤ W v) (hWi : (∫ v, W v ∂μ) ≤ T)
    (hε : μ.real bad ≤ ε) (hl : |lead| ≤ k)
    (hgood : ∀ v ∉ bad, |Q v-lead| ≤ a*W v+b)
    (hzero : ∀ v ∈ bad, Q v = 0) :
    |(∫ v, Q v ∂μ)-lead| ≤ a*T+b+k*ε := by
  have hi := hQ.sub (integrable_const lead)
  have hI : Integrable (fun v => a*W v+b+bad.indicator (fun _ => k) v) μ :=
    ((hW.const_mul a).add (integrable_const b)).add
      ((integrable_const k).indicator hbad)
  have hpoint (v : Ω) : |Q v-lead| ≤ a*W v+b+bad.indicator (fun _ => k) v := by
    by_cases hv : v ∈ bad
    · rw [hzero v hv,zero_sub,abs_neg,Set.indicator_of_mem hv]
      exact hl.trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg ha (hW₀ v)) hb))
    · rw [Set.indicator_of_notMem hv,add_zero]
      exact hgood v hv
  calc
    _ = |∫ v, Q v-lead ∂μ| := by rw [integral_sub hQ (integrable_const _),integral_const,
      probReal_univ,one_smul]
    _ ≤ ∫ v, |Q v-lead| ∂μ := by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ) (fun v => Q v-lead))
    _ ≤ ∫ v, a*W v+b+bad.indicator (fun _ => k) v ∂μ := integral_mono hi.abs hI hpoint
    _ ≤ _ := by
      have hleft : Integrable (fun v => a*W v+b) μ :=
        (hW.const_mul a).add (integrable_const b)
      have hw : Integrable (fun v => a*W v) μ := hW.const_mul a
      rw [integral_add hleft
        ((integrable_const k).indicator hbad),integral_add hw (integrable_const b),
        integral_const_mul,integral_const,probReal_univ,one_smul,
        integral_indicator hbad,integral_const]
      have he : (μ.restrict bad).real Set.univ = μ.real bad := by
        simp [Measure.real,Measure.restrict_apply MeasurableSet.univ]
      rw [he,smul_eq_mul,mul_comm (μ.real bad) k]
      gcongr

/-- The sixth moment and bad probability can be pulled back through the
window-restriction map without requiring injectivity. -/
theorem output_moment_pullback {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (o : Lattice) (b : ℝ) (μ : Measure (Config G n))
    [IsProbabilityMeasure μ] (hb : 0 < b) (R M : ℝ) :
    let S := spinWindow o (spinRadius 1 b)
    let ν := μ.map (spinRestrict T S)
    let z : S := ⟨o,spinWindow_centre _ _⟩
    let size := fun q : Config S n => (spinSize z b 1 q).toReal^6
    let W := fun V => size (spinRestrict T S V)
    let bad := {V | ¬ spinGood b 3 (spinRestrict T S V)}
    Integrable size ν → (∫ q, size q ∂ν) ≤ R →
      ν {q | ¬ spinGood b (1/2) q} ≤ ENNReal.ofReal (b^(-M)) →
    MeasurableSet bad ∧ Integrable W μ ∧ (∫ V, W V ∂μ) ≤ R ∧
      μ.real bad ≤ b^(-M) := by
  intro S ν z size W bad hi hm ht
  have hmp := lift_measurePreserving T S μ
  have hgood : MeasurableSet {q : Config S n | spinGood b 3 q} :=
    spinGood_measurable _ _
  have hbad : MeasurableSet bad := hmp.measurable hgood.compl
  have hmap : μ bad = ν {q | ¬ spinGood b 3 q} :=
    (Measure.map_apply hmp.measurable hgood.compl).symm
  refine ⟨hbad,(integrable_map_measure hi.aestronglyMeasurable
    hmp.measurable.aemeasurable).1 hi,?_,?_⟩
  · rw [← integral_map hmp.measurable.aemeasurable hi.aestronglyMeasurable]
    exact hm
  · unfold Measure.real
    rw [hmap]
    have hbadB : ν {q | ¬ spinGood b 3 q} ≤ ENNReal.ofReal (b^(-M)) :=
      (measure_mono (show {q : Config S n | ¬ spinGood b 3 q} ⊆
        {q | ¬ spinGood b (1/2) q} from fun q hq h =>
          hq (fun e he => (h e he).trans (by
            have hn : 0 ≤ spinNoise b := by unfold spinNoise; positivity
            gcongr; norm_num)))).trans ht
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbadB).trans
      (by rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hb.le _)])

end SigmaModel.SpinCovarianceProof
