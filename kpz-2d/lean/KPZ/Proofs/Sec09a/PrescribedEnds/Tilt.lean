module

public import KPZ.Proofs.Sec09a.PrescribedEnds.Join
public import KPZ.Statements.Sec08.Tails
public import KPZ.Proofs.Sec09a.PrescribedEnds.Entropy
import KPZ.Proofs.Sec09a.PrescribedEnds.InfoBound
import KPZ.Proofs.Sec08.TailsHeight.ExpMoment
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Entropy estimates for the pasted height and join error

The two tails in the proof of Lemma 9.6 provide integrability after the tilt.
Transfer the scalar height law to the original probability space using its
density with respect to the original height law.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {B : Type} [MeasurableSpace B] {P : Measure B} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → B → ℝ} {η : Mollifier} {d v s u : ℝ}

public theorem measurable_prescribedHeight (hd : 0 < d) (hv : 0 ≤ v) (T : ℝ) :
    Measurable (coordinateHeight η d v ⊤ 0 T 0 0) := by
  let H (p : (Plane × Plane) × (NoiseSpace ⊤ → ℝ)) :=
    coordinateHeight η d v ⊤ 0 T p.1.1 p.1.2 p.2
  have hH : Measurable H := measurable_coordinateHeight η hd hv (by simp)
  change Measurable (H ∘ fun (c : NoiseSpace ⊤ → ℝ) => ((0, 0), c))
  exact hH.comp (measurable_const.prodMk measurable_id)

public theorem joinError_exp (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hs : 2 ≤ s) (hu : 2 ≤ u) {C : ℝ} (hC : 0 < C)
    (hTail : ∀ z : ℝ, 0 ≤ z →
      P {ω | z < |twoEndedHeight η d v ξ 0 (s + 2 * u) 0 0 ω -
        Real.log (cutMass η d v ξ (joinTimes s u) 0 0 ω).toReal|} ≤
        ENNReal.ofReal (C * 2 * Real.exp (-z / 2))) :
    (∫⁻ c, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) *
      |coordinateJoinError η d v ⊤ (joinTimes s u) 0 0 c|)) ∂P.map (noiseConfig ξ)) ≤
        ENNReal.ofReal (1 + C * 2) := by
  let E := coordinateJoinError η d v ⊤ (joinTimes s u) 0 0
  let ν := P.map (noiseConfig ξ)
  have hc := measurable_config hξ.measurable_uncurry
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hE : Measurable E := measurable_coordinateJoinError η hd hv (by simp) _ _ _
  have he := ae_coordinateJoinError η hd hv le_top hξ.toIsWhiteNoise (joinTimes s u)
    (joinTimes_spacing hs hu) 0 0
  have ht (z : ℝ) (hz : 0 ≤ z) : ν {c | z < |E c|} ≤
      ENNReal.ofReal (C * 2 * Real.exp (-(1 / 2) * z)) := by
    have hset : MeasurableSet {c | z < |E c|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hE)
    rw [Measure.map_apply hc hset]
    have hn : -(1 / 2 : ℝ) * z = -z / 2 := by ring
    rw [hn]
    refine le_trans (le_of_eq (measure_congr ?_)) (hTail z hz)
    filter_upwards [he] with ω hω
    change (z < |E (noiseConfig ξ ω)|) = (_ < _)
    change E (noiseConfig ξ ω) = _ at hω
    rw [hω]
    rfl
  have hb := TailsHeight.lintegral_exp_le_of_tail (continuous_abs.measurable.comp hE)
    (fun c => abs_nonneg (E c)) (show 0 ≤ C * 2 by positivity) (by norm_num : 0 < (1 / 4 : ℝ))
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) ht
  have hnorm : (1 + C * 2 * (1 / 4) / (1 / 2 - 1 / 4) : ℝ) = 1 + C * 2 := by ring
  rw [hnorm] at hb
  exact hb

public theorem integrable_tilt_height (h5 : ConcavityTails.partHeight.Stmt)
    {T : ℝ} (hT : 2 ≤ T) (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 < v)
    {Q : Measure (NoiseSpace ⊤ → ℝ)} [IsProbabilityMeasure Q]
    (hkl : klDiv Q (P.map (noiseConfig ξ)) ≠ ⊤) :
    Integrable (coordinateHeight η d v ⊤ 0 T 0 0) Q := by
  obtain ⟨C, c, _, hc, h⟩ := h5
  let H := coordinateHeight η d v ⊤ 0 T 0 0
  let m := meanHeight η d v P ξ T
  let A := twoEndedGrowthSize η d v P ξ T
  let ν := P.map (noiseConfig ξ)
  have hT' : 0 + 2 ≤ T := by simpa only [zero_add] using hT
  have hc₀ := measurable_config hξ.measurable_uncurry
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hc₀.aemeasurable).2 inferInstance
  have hr : 0 < c / A := div_pos hc (zero_lt_one.trans_le (growth_one_le η d v P ξ T))
  have hH : Measurable H := measurable_prescribedHeight (η := η) hd hv.le T
  have he := ae_coordinateHeight η hd hv.le le_top hT' hξ.toIsWhiteNoise
  have hbound := (h η d v ⊤ hd hv le_top B P ξ hξ 0 T hT' 0 0).2.1
  simp only [sub_zero] at hbound
  have hM : (∫⁻ w, ENNReal.ofReal (Real.exp (c / A * |H w - m|)) ∂ν) ≤ ENNReal.ofReal C := by
    have hh : Measurable (fun w => ENNReal.ofReal (Real.exp (c / A * |H w - m|))) :=
      ENNReal.measurable_ofReal.comp (((continuous_abs.measurable.comp (hH.sub_const _)).const_mul _).exp)
    rw [lintegral_map hh hc₀]
    refine (le_of_eq (lintegral_congr_ae (he.mono fun ω hω => ?_))).trans hbound
    have hω' : H (noiseConfig ξ ω) = _ := hω 0 0
    rw [hω', div_mul_eq_mul_div]
    rfl
  have hI := (integral_abs_le_of_lintegral_exp hkl (hX := hH.sub_const m) hr hM).1
  exact (hI.add (integrable_const m)).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- Lift the scalar height distribution after pasting to the original sample space. -/
public theorem lift_prescribedHeight {T : ℝ} (hT : 2 ≤ T) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {Q : Measure (NoiseSpace ⊤ → ℝ)} [IsProbabilityMeasure Q]
    (hQ : klDiv Q (P.map (noiseConfig ξ)) ≠ ⊤)
    (hI : Integrable (coordinateHeight η d v ⊤ 0 T 0 0) Q) :
    ∃ P' : Measure B, IsProbabilityMeasure P' ∧ klDiv P' P ≤ klDiv Q (P.map (noiseConfig ξ)) ∧
      Integrable (twoEndedHeight η d v ξ 0 T 0 0) P' ∧
      (∫ w, twoEndedHeight η d v ξ 0 T 0 0 w ∂P') = ∫ c, coordinateHeight η d v ⊤ 0 T 0 0 c ∂Q := by
  let H := coordinateHeight η d v ⊤ 0 T 0 0
  let F := twoEndedHeight η d v ξ 0 T 0 0
  have hT' : 0 + 2 ≤ T := by simpa only [zero_add] using hT
  have hH : Measurable H := measurable_prescribedHeight (η := η) hd hv T
  have hF : Measurable F :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top B P ξ hξ.toIsWhiteNoise 0 T hT').2.1 0 0
  have hc := measurable_config hξ.measurable_uncurry
  have hmap : (P.map (noiseConfig ξ)).map H = P.map F := by
    rw [Measure.map_map hH hc]
    exact Measure.map_congr ((ae_coordinateHeight η hd hv le_top hT' hξ.toIsWhiteNoise).mono
      fun _ h => h 0 0)
  have hkl := klDiv_map_le Q (P.map (noiseConfig ξ)) hH
  rw [hmap] at hkl
  have hQ' : Q.map H ≪ P.map F := (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top hQ hkl)).1
  let _ : IsProbabilityMeasure (Q.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  obtain ⟨P', hprob, he, hkl'⟩ := liftLaw hF hQ'
  have hi : Integrable id (Q.map H) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hH.aemeasurable).2 hI
  refine ⟨P', hprob, hkl'.symm ▸ hkl, ?_, ?_⟩
  · rw [← he] at hi
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable).1 hi
  · calc
      _ = ∫ x, id x ∂P'.map F := (integral_map hF.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = _ := by rw [he, integral_map hH.aemeasurable measurable_id.aestronglyMeasurable]; rfl

end KPZ.PrescribedEnds
