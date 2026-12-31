module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Sec09a.Deficit.VertexBound
import Mathlib.Analysis.Complex.ExponentialBounds
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The loss of a factor two in confined mass in Step 1 of the proof of Lemma 9.22.
The argument uses the sampled-path kernel. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

/-- A fixed disk loses at most half the two-ended mass unless the conditional
escape probability is at least one half. -/
public theorem confined_mass_trial {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v a b H q p : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hab : a + 2 ≤ b) (hq : 0 ≤ q)
    {o x y : Plane} {R : ℝ}
    (hpath : sampledLaw η d v P ξ (Icc (a + 1) (b - 1)) a b
          (Kernel.const Ω (Measure.dirac (x, y)))
          (univ ×ˢ {X : Path | ∀ r ∈ Icc (a + 1) (b - 1) ∩ Icc a b,
            X r ∈ Metric.closedBall o R}ᶜ) ≤ ENNReal.ofReal q)
    (hheight : p ≤ P.real {ω | H + Real.log 2 < twoEndedHeight η d v ξ a b x y ω}) :
    p - 2 * q ≤ P.real {ω | ENNReal.ofReal (Real.exp H) <
        restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b
          (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o R) ω} := by
  let J := Icc (a + 1) (b - 1) ∩ Icc a b
  let E : Set Path := {X | ∀ r ∈ J, X r ∈ Metric.closedBall o R}
  have hE : MeasurableSet E := by
    have he : E = ⋂ r : (J : Set ℝ), (fun X : Path => X r) ⁻¹' Metric.closedBall o R := by
      ext X
      simp [E]
    rw [he]
    exact (isClosed_iInter fun r : J => Metric.isClosed_closedBall.preimage
      (show Continuous (fun X : Path => X (r : ℝ)) from continuous_eval_const _)).measurableSet
  obtain ⟨K, hK, hlaw, hfiber⟩ := SampledPath.sampledPath_fiber (η := η)
    (x := x) (y := y) hd hv le_top hξ.toIsWhiteNoise hab
  let : IsMarkovKernel K := hK
  change sampledLaw η d v P ξ (Icc (a + 1) (b - 1)) a b
    (Kernel.const Ω (Measure.dirac (x, y))) (univ ×ˢ Eᶜ) ≤ _ at hpath
  rw [hlaw, Measure.compProd_apply_prod MeasurableSet.univ hE.compl, setLIntegral_univ]
    at hpath
  let Bad : Set Ω := {ω | 1 / 2 ≤ K ω Eᶜ}
  have hbad : P.real Bad ≤ 2 * q := by
    have hmark := mul_meas_ge_le_lintegral (μ := P) (K.measurable_coe hE.compl) (1 / 2)
    have h := ENNReal.toReal_mono (by simp) (hmark.trans hpath)
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hq] at h
    change 1 / 2 * P.real Bad ≤ q at h
    linarith only [h]
  let High : Set Ω := {ω | H + Real.log 2 < twoEndedHeight η d v ξ a b x y ω}
  let Trial : Set Ω := {ω | ENNReal.ofReal (Real.exp H) <
        restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b
          (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o R) ω}
  have hsub : ∀ᵐ ω ∂P, ω ∈ High \ Bad → ω ∈ Trial := by
    filter_upwards [hfiber] with ω hω hmem
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ K ω E := by
      have hsum : K ω E + K ω Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
      have hlt : K ω Eᶜ < 1 / 2 := lt_of_not_ge hmem.2
      by_contra! hlt'
      have h := ENNReal.add_lt_add hlt' hlt
      rw [hsum, ← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)] at h
      exact (lt_irrefl _ h)
    let F := twoEndedHeight η d v ξ a b x y ω
    have hweight := Foundations.Measurability.measurable_factor η hd hv (by simp)
      hξ.measurable_uncurry (I := Icc (a + 1) (b - 1)) measurableSet_Icc a b
      (G := 1) measurable_const
    have hW : Measurable fun X : Path => ENNReal.ofReal (weight η d v ξ J X ω) := by
      simpa only [J, Function.comp_def, id_eq, Pi.one_apply, one_mul] using
        hweight.comp (measurable_id.prodMk (measurable_const (a := ω)))
    have hr : K ω E = ENNReal.ofReal (Real.exp (-F)) *
        restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b
          (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o R) ω := by
      rw [hω, withDensity_apply _ hE, restrictedMass, Kernel.const_apply, lintegral_dirac]
      change _ = _ * (∫⁻ X, E.indicator _ X ∂bridge a b x y)
      rw [lintegral_indicator hE, lintegral_const_mul _ hW]
    have he : Real.exp H < Real.exp F / 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub, Real.exp_lt_exp]
      have hh : H + Real.log 2 < F := hmem.1
      linarith only [hh]
    have h := mul_le_mul_right hhalf (ENNReal.ofReal (Real.exp F))
    rw [hr, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos F).le, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h
    change ENNReal.ofReal _ < _
    refine ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 he).trans_le ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
    simpa only [ENNReal.ofReal_ofNat, one_div, mul_comm] using h
  have hle : P.real (High \ Bad) ≤ P.real Trial :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hcover : P.real High ≤ P.real (High \ Bad) + P.real Bad :=
    (measureReal_mono (by intro ω hω; by_cases hB : ω ∈ Bad <;> simp [hω, hB])).trans
      (measureReal_union_le _ _)
  change p ≤ P.real High at hheight
  change p - 2 * q ≤ P.real Trial
  linarith only [hheight, hbad, hle, hcover]

/-- Uniform fixed-endpoint probability for the confined height in Step 1. -/
public theorem disk_trial {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v a b M γ C c B : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 < v) (hab : a + 2 ≤ b) (hM : 2 ≤ M) (hC : 0 ≤ C)
    {o x y : Plane}
    (hx : ‖x - o‖ ≤ Real.sqrt ((b - a) * twoEndedGrowthSize η d v P ξ (b - a)))
    (hxy : ‖y - x‖ ≤ M ^ 2 * Real.sqrt ((b - a) * twoEndedGrowthSize η d v P ξ (b - a)))
    (htail : let r := Real.sqrt ((b - a) * twoEndedGrowthSize η d v P ξ (b - a))
      sampledLaw η d v P ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac (x, y)))
        {p | ∃ u ∈ Icc a b, M ^ 2 / 2 * r <
          ‖p.2 u - x - ((u - a) / (b - a)) • (y - x)‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * (M ^ 2 / 2) ^ 2))))
    (hhigh : Real.exp (-(B * (2 * M + 4) ^ 2)) ≤ P.real {ω |
      γ * (b - a) + (2 * M + 3) * twoEndedGrowthSize η d v P ξ (b - a) <
        twoEndedHeight η d v ξ 0 (b - a) 0 0 ω}) :
    let A := twoEndedGrowthSize η d v P ξ (b - a)
    let r := Real.sqrt ((b - a) * A)
    Real.exp (-(B * (2 * M + 4) ^ 2)) - 2 * (C * Real.exp (-(c * (M ^ 2 / 2) ^ 2))) ≤
      P.real {ω | ENNReal.ofReal (Real.exp (γ * (b - a) + (2 * M + 2) * A)) <
        restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac (x, y)))
          (Metric.closedBall o (2 * M ^ 2 * r)) ω} := by
  let A := twoEndedGrowthSize η d v P ξ (b - a)
  let r := Real.sqrt ((b - a) * A)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hab' : 0 < b - a := by linarith
  have hMsq : 2 ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 2)]
  have he := deficit_height_identDistrib (η := η) hξ.toIsWhiteNoise hd hv.le a b hab x y
  have hhigh' : Real.exp (-(B * (2 * M + 4) ^ 2)) ≤ P.real {ω |
      γ * (b - a) + (2 * M + 3) * A < twoEndedHeight η d v ξ a b x y ω} := by
    have hh := he.measure_mem_eq (measurableSet_Ioi (a := γ * (b - a) + (2 * M + 3) * A))
    change P {ω | γ * (b - a) + (2 * M + 3) * A < twoEndedHeight η d v ξ a b x y ω} =
      P {ω | γ * (b - a) + (2 * M + 3) * A < twoEndedHeight η d v ξ 0 (b - a) 0 0 ω} at hh
    simpa only [measureReal_def, hh] using
      (show _ ≤ P.real {ω | γ * (b - a) + (2 * M + 3) * A <
        twoEndedHeight η d v ξ 0 (b - a) 0 0 ω} from hhigh)
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hlog : Real.log 2 ≤ A := (by linarith only [Real.log_two_lt_d9] : Real.log 2 ≤ 1).trans hA
  refine confined_mass_trial hξ hd hv.le hab (by positivity) ?_ (hhigh'.trans (measureReal_mono ?_))
  · refine (measure_mono ?_).trans htail
    intro w hw
    have hleave : ¬ ∀ u ∈ Icc (a + 1) (b - 1) ∩ Icc a b,
        w.2 u ∈ Metric.closedBall o (2 * M ^ 2 * r) := hw.2
    push Not at hleave
    obtain ⟨u, hu, hou⟩ := hleave
    refine ⟨u, hu.2, ?_⟩
    have hq₀ : 0 ≤ (u - a) / (b - a) := div_nonneg (sub_nonneg.mpr hu.2.1) hab'.le
    have hq₁ : (u - a) / (b - a) ≤ 1 := (div_le_one hab').2 (by linarith only [hu.2.2])
    have hchord : ‖((u - a) / (b - a)) • (y - x)‖ ≤ M ^ 2 * r := by
      rw [norm_smul, Real.norm_of_nonneg hq₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq₁).trans hxy
    have hout : 2 * M ^ 2 * r < ‖w.2 u - o‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hou
    have ht := norm_add_le (w.2 u - x) (x - o)
    rw [sub_add_sub_cancel] at ht
    have hdev := norm_add_le (w.2 u - x - ((u - a) / (b - a)) • (y - x))
      (((u - a) / (b - a)) • (y - x))
    rw [sub_add_cancel] at hdev
    have hm := mul_le_mul_of_nonneg_right hMsq hr
    nlinarith only [hout, ht, hdev, hchord, hm, hx]
  · intro ω hω
    change γ * (b - a) + (2 * M + 2) * A + Real.log 2 < _
    change γ * (b - a) + (2 * M + 3) * A < _ at hω
    linarith only [hlog, hω]

end KPZ.IntervalLocal
