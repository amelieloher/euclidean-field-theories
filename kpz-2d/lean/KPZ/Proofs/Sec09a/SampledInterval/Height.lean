module

public import KPZ.Proofs.Sec09a.SampledInterval.Moments
public import KPZ.Statements.Sec09a.Deficit
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Additivity.Weight
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import KPZ.Proofs.Common.GaussianKernels

/-!
# Heights on shifted intervals

We apply the vertex bound to a time translation of the noise and use the exact
transformation of the bridge mass. This gives integrable upper bounds for the
sampled pieces in the proof of Lemma 9.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SampledIntervalProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v N : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

public theorem height_time_shift (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s < t) :
    ∃ ξ' : NoiseSpace ⊤ → Ω → ℝ, IsRegularWhiteNoise ⊤ ξ' P ∧
      ∀ x y ω, twoEndedHeight η d v ξ s t x y ω =
        twoEndedHeight η d v ξ' 0 (t - s) x y ω := by
  let g : C(ℝ, Plane) := ⟨fun r => 0 + r • 0, by fun_prop⟩
  let S := spaceTimeShift ⊤ (-s) g
  let ξ' := mapNoise (l := ⊤) (l' := ⊤) S 1 ξ
  refine ⟨ξ', ?_, ?_⟩
  · have hS := (spaceTimeMaps ⊤ (by simp)).1 (-s) g g.continuous.measurable
    exact (mapNoise_isWhiteNoise ⊤ ⊤ S 1 hS.1 one_ne_zero
      (by rw [hS.2]; simp) Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  · have hm (x y : Plane) : twoEndedMass η d v ξ' 0 (t - s) x y =
        twoEndedMass η d v ξ s t x y := by
      have H := ((massTransform η d v ⊤ hd hv (by simp) Ω P ξ
        hξ.toIsWhiteNoise.measurable_uncurry (Icc (s + 1) (t - 1))
        measurableSet_Icc (Metric.isBounded_Icc _ _) s t hst
        (Kernel.const Ω (Measure.dirac (x, y))) inferInstance 1 measurable_const).1 (-s) 0 0).1
      have hI : (fun r : ℝ => r - -s) ⁻¹' Icc (s + 1) (t - 1) = Icc 1 (t - s - 1) := by
        ext r
        simp only [mem_preimage, mem_Icc]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      have he : (fun p : Plane × Plane => (p.1 + (0 + s • 0), p.2 + (0 + t • 0))) = id := by
        ext p <;> simp
      simp only [ContinuousMap.coe_mk, he, Kernel.map_id, add_neg_cancel, ← sub_eq_add_neg,
        hI] at H
      unfold twoEndedMass
      rw [mass_eq_pathMass, mass_eq_pathMass, zero_add]
      exact H
    intro x y ω
    unfold twoEndedHeight
    have he : (∀ a b, twoEndedMass η d v ξ' 0 (t - s) a b ω ≠ ⊤) =
        (∀ a b, twoEndedMass η d v ξ s t a b ω ≠ ⊤) := by
      apply propext
      constructor <;> intro H a b
      · rw [← hm]
        exact H a b
      · rw [hm]
        exact H a b
    rw [he, hm]

public theorem measurable_sampled_freeHeight (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s + 2 ≤ t) :
    Measurable fun p : Ω × Path => freeHeight η d v ξ s t (p.2 s) (p.2 t) p.1 := by
  have H := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ s t hst
  have hm : Measurable (fun q : (Plane × Plane) × Ω =>
      twoEndedHeight η d v ξ s t q.1.1 q.1.2 q.2) :=
    measurable_uncurry_of_continuous_of_measurable H.2.2.2 (fun z => H.2.1 z.1 z.2)
  have he (r : ℝ) : Measurable fun p : Ω × Path => p.2 r :=
    (ContinuousMap.measurable_eval r).comp measurable_snd
  exact (hm.comp (((he s).prodMk (he t)).prodMk measurable_fst)).add
    (Real.measurable_log.comp (by unfold heatKernel; fun_prop))

public theorem integrable_sampled_height_upper (h : VertexBound.Stmt) {Cw : ℝ} (hCw : 1 ≤ Cw)
    (hw : TwoSidedWindow Cw d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) (hN : 2 ≤ N)
    {s t : ℝ} (hst : s + 2 ≤ t)
    (hs : Integrable (fun p : Ω × Path => ‖p.2 s‖ ^ 2) (heightSampledLaw η d v P ξ N))
    (ht : Integrable (fun p : Ω × Path => ‖p.2 t‖ ^ 2) (heightSampledLaw η d v P ξ N)) :
    ∃ U : Ω × Path → ℝ, Integrable U (heightSampledLaw η d v P ξ N) ∧
      ∀ᵐ p ∂heightSampledLaw η d v P ξ N, freeHeight η d v ξ s t (p.2 s) (p.2 t) p.1 ≤ U p := by
  let μ := heightSampledLaw η d v P ξ N
  have hfst : μ.map Prod.fst = P :=
    heightSampledLaw_map_fst hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hN
  have hp : IsProbabilityMeasure μ := ⟨by
    have H := congrArg (fun ν : Measure Ω => ν univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ, measure_univ] using H⟩
  obtain ⟨ξ', hξ', hshift⟩ := height_time_shift (η := η) hw.d_pos hw.v_pos.le hξ
    (show s < t by linarith)
  obtain ⟨C, hC, h⟩ := h η Cw hCw
  obtain ⟨V, _hV, hVi, _, hae⟩ := h Ω P ξ' hξ' d v hw (t - s) (by linarith)
  let A := twoEndedGrowthSize η d v P ξ' (t - s)
  let M := meanHeight η d v P ξ' (t - s) - Real.log (2 * Real.pi * (t - s))
  let U (p : Ω × Path) := M + (C * A) *
    (Real.exp (V p.1) + (4 + ‖p.2 s‖ ^ 2 + ‖p.2 t‖ ^ 2))
  refine ⟨U, ?_, ?_⟩
  · have hVi' : Integrable (fun ω => Real.exp (V ω)) (μ.map Prod.fst) := by rwa [hfst]
    have hEi := hVi'.comp_measurable measurable_fst
    exact (integrable_const M).add
      ((hEi.add (((integrable_const 4).add hs).add ht)).const_mul (C * A))
  · have hA : 0 ≤ A := by unfold A twoEndedGrowthSize; positivity
    have hae' : ∀ᵐ ω ∂μ.map Prod.fst, ∀ x y, twoEndedHeight η d v ξ' 0 (t - s) x y ω ≤
        meanHeight η d v P ξ' (t - s) +
          C * A * (V ω + Real.log (2 + ‖x‖ + ‖y‖)) := by rwa [hfst]
    have hL := ae_of_ae_map measurable_fst.aemeasurable hae'
    filter_upwards [hL] with p hp
    have hlog : Real.log (2 + ‖p.2 s‖ + ‖p.2 t‖) ≤ 4 + ‖p.2 s‖ ^ 2 + ‖p.2 t‖ ^ 2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by
        nlinarith only [sq_nonneg (‖p.2 s‖ - 1), sq_nonneg (‖p.2 t‖ - 1)])
    calc
      _ ≤ M + C * A * (V p.1 + Real.log (2 + ‖p.2 s‖ + ‖p.2 t‖)) := by
        rw [freeHeight, hshift, KPZ.log_heatKernel (by linarith : 0 < t - s)]
        have hh := hp (p.2 s) (p.2 t)
        have hq : 0 ≤ ‖p.2 t - p.2 s‖ ^ 2 / (2 * (t - s)) := div_nonneg (sq_nonneg _) (by linarith)
        dsimp only [M]
        linarith only [hh, hq]
      _ ≤ U p := by
        have hVexp : V p.1 ≤ Real.exp (V p.1) := by linarith [Real.add_one_le_exp (V p.1)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (add_le_add hVexp hlog) (mul_nonneg hC.le hA)) M

end KPZ.SampledIntervalProof
