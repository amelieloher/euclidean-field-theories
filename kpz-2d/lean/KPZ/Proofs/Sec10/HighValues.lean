module

import KPZ.Proofs.Sec10.Boxes.Confinement
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.CellCoupling
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Closed.MeanAndHighValues
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Lemma 10.3, from planar high values and confinement in the centered cell.
The confinement argument follows the kernel and Markov estimate in
`KPZ.Proofs.Sec09a.Attempt.Confine`. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ

public theorem periodicHighValues : PeriodicHighValues.Stmt := by
  intro η Cw M hCw hM
  obtain ⟨D, T, _, hhigh⟩ := meanAndHighValues η Cw hCw
  obtain ⟨C, c, hC, hc, htail⟩ := sampledPathTails
  let q := Real.exp (-(D * (1 + (M + 1)) ^ 2)) / 2
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨L, hL, hsmall⟩ := KPZ.Boxes.cutoff_exists (C := C) hc hq
  refine ⟨4 * L, max 2 T, q, by linarith, le_max_left .., hq, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw s t ht hperiod
  have ht2 : 2 ≤ t := (le_max_left 2 T).trans ht
  have ht0 : (0 : ℝ) + 2 ≤ t := by simpa using ht2
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal hw.d_le_one).trans
    (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ l from (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl))
  obtain ⟨W, mW, Q, ζl, ζ, hQ, hζl, hζ, hcouple⟩ :=
    Foundations.cellCoupling η l (lt_of_lt_of_le (by norm_num) hl) hlt
  let : MeasurableSpace W := mW
  let : IsProbabilityMeasure Q := hQ
  have hP (u : ℝ) (hu : 2 ≤ u) :=
    Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise 0 u (by simpa using hu)
  have hZ (u : ℝ) (hu : 2 ≤ u) :=
    Foundations.twoEndedConvex η d v ⊤ hd hv le_top W Q ζ hζ.toIsWhiteNoise 0 u (by simpa using hu)
  have hmap (u : ℝ) (hu : 2 ≤ u) :
      P.map (twoEndedHeight η d v ξ 0 u 0 0) = Q.map (twoEndedHeight η d v ζ 0 u 0 0) :=
    KPZ.Boxes.eval_law ((hP u hu).2.1 0 0) ((hZ u hu).2.1 0 0)
      (Foundations.twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise W Q ζ
        hζ.toIsWhiteNoise 1 (fun _ => 0) (fun _ => u) (fun _ => 0) (fun _ => 0)
        (fun _ => by simpa using hu))
  have hA : twoEndedGrowthSize η d v P ξ t = twoEndedGrowthSize η d v Q ζ t := by
    unfold twoEndedGrowthSize
    simpa only [variance_map measurable_id.aemeasurable ((hP t ht2).2.1 0 0).aemeasurable,
      variance_map measurable_id.aemeasurable ((hZ t ht2).2.1 0 0).aemeasurable, Function.id_comp]
      using congrArg (fun N => 1 + Real.sqrt (variance id N)) (hmap t ht2)
  have hvel : velocity η d v P ξ = velocity η d v Q ζ := by
    unfold velocity limUnder
    apply congrArg lim
    apply Filter.map_congr
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    have hp := integral_map (μ := P) ((hP u hu).2.1 0 0).aemeasurable (f := id) measurable_id.aestronglyMeasurable
    have hz := integral_map (μ := Q) ((hZ u hu).2.1 0 0).aemeasurable (f := id) measurable_id.aestronglyMeasurable
    rw [hmap u hu] at hp
    simpa only [meanHeight, id_eq] using congrArg (fun x : ℝ => x / u) (hp.symm.trans hz)
  rw [hA, hvel]
  let A := twoEndedGrowthSize η d v Q ζ t
  let γ := velocity η d v Q ζ
  let F := twoEndedHeight η d v ζ 0 t 0 0
  let G := twoEndedHeight η d v ζl 0 t 0 0
  let B := Metric.closedBall (0 : Plane) (l.toReal / 4)
  let I := Icc 1 (t - 1)
  let ν := Kernel.const W (Measure.dirac ((0 : Plane), (0 : Plane)))
  let E : Set Path := {X | ∀ r ∈ I ∩ Icc 0 t, X r ∈ B}
  have hE : MeasurableSet E := measurableSet_setOf_mem_tube _ _ (fun _ => Metric.isClosed_closedBall)
  have hG := Foundations.twoEndedConvex η d v l hd hv hdl W Q ζl hζl.toIsWhiteNoise 0 t ht0
  have hMl := (Foundations.twoEndedConvex η d v l hd hv hdl Ωl Pl ξl hξl.toIsWhiteNoise
    0 t ht0).2.1 0 0
  have hMs := (Foundations.twoEndedConvex η d v l hd hv hdl Ωl Pl ξl hξl.toIsWhiteNoise
    s (s + t) (by linarith)).2.1 0 0
  have hshift := (Foundations.twoEndedInvariance η d v l hd hv hdl Ωl Pl ξl hξl.toIsWhiteNoise
    0 0 s 1 (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => 0) (fun _ => ht0)).1
  simp only [zero_add, add_zero, smul_zero, add_comm t s] at hshift
  have hm := (KPZ.Boxes.eval_law hMs hMl hshift).trans (KPZ.Boxes.eval_law hMl (hG.2.1 0 0)
    (Foundations.twoEndedLaw η d v l hd hv hdl Ωl Pl ξl hξl.toIsWhiteNoise W Q ζl
      hζl.toIsWhiteNoise 1 (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => 0) (fun _ => ht0)))
  have hevent : Pl {ω | γ * t + M * A < twoEndedHeight η d v ξl s (s + t) 0 0 ω} =
      Q {ω | γ * t + M * A < G ω} := by
    have he := congrArg (fun N : Measure ℝ => N (Ioi (γ * t + M * A))) hm
    change Pl (_ ⁻¹' Ioi (γ * t + M * A)) = Q (G ⁻¹' Ioi (γ * t + M * A))
    simpa only [Measure.map_apply hMs measurableSet_Ioi, Measure.map_apply (hG.2.1 0 0)
      measurableSet_Ioi] using he
  rw [hevent]
  have hheight : 2 * q ≤ Q.real {ω | γ * t + (M + 1) * A < F ω} := by
    have hh := (hhigh W Q ζ hζ d v hw t ht2).2 ((le_max_right 2 T).trans ht)
      (M + 1) (by linarith)
    dsimp [q, A, γ, F]
    linarith only [hh]
  have hkr : L * Real.sqrt (t * A) ≤ l.toReal / 4 := by
    rw [growthRadius, hA] at hperiod
    dsimp [A]
    nlinarith only [hperiod]
  have hsubset : (univ ×ˢ Eᶜ : Set (W × Path)) ⊆
      {p | ∃ r ∈ Icc 0 t, L * Real.sqrt (t * A) < ‖p.2 r‖} := by
    intro p hp
    have hn : ¬ ∀ r ∈ I ∩ Icc 0 t, p.2 r ∈ B := hp.2
    push Not at hn
    obtain ⟨r, hr, hB⟩ := hn
    exact ⟨r, hr.2, hkr.trans_lt (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hB)⟩
  obtain ⟨K, hK, hlaw, hfiber⟩ := SampledPath.sampledPath_fiber (η := η)
    (x := 0) (y := 0) hd hv le_top hζ.toIsWhiteNoise ht0
  let : IsMarkovKernel K := hK
  have hbound := (measure_mono hsubset).trans (by
    simpa only [zero_add, sub_zero, sub_self, smul_zero, neg_mul] using
      (htail η d v ⊤ hd hw.v_pos le_top W Q ζ hζ 0 t ht0 0 0).2 L (by linarith))
  simp only [zero_add] at hlaw
  rw [hlaw, Measure.compProd_apply_prod MeasurableSet.univ hE.compl, setLIntegral_univ] at hbound
  let Bad : Set W := {ω | 1 / 2 ≤ K ω Eᶜ}
  have hbad : Q.real Bad ≤ q := by
    have hmark := mul_meas_ge_le_lintegral (μ := Q) (K.measurable_coe hE.compl) (1 / 2)
    have hh := ENNReal.toReal_mono (by simp) (hmark.trans hbound)
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ C * Real.exp (-(c * L ^ 2)))] at hh
    change 1 / 2 * Q.real Bad ≤ _ at hh
    linarith only [hh, hsmall]
  let H : Set W := {ω | γ * t + (M + 1) * A < F ω}
  let J : Set W := {ω | γ * t + M * A < G ω}
  have hcoupled := hcouple d v hd hv hdl 0 t (by linarith) I
    (by classical
        refine ⟨{I}, ?_, by simp⟩
        intro S hS
        rw [Finset.mem_singleton.mp hS]
        exact ⟨ordConnected_Icc, isCompact_Icc.isBounded⟩) 0 0
  have hsub : ∀ᵐ ω ∂Q, ω ∈ H \ Bad → ω ∈ J := by
    filter_upwards [hfiber, hcoupled, hG.1] with ω hω hmass hexp hmem
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ K ω E := by
      have hsum : K ω E + K ω Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
      have hlt : K ω Eᶜ < 1 / 2 := lt_of_not_ge hmem.2
      by_contra! hlt'
      have h := ENNReal.add_lt_add hlt' hlt
      rw [hsum, ← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)] at h
      exact (lt_irrefl _ h)
    have hweight := Foundations.Measurability.measurable_factor η hd hv (by simp)
      hζ.measurable_uncurry (I := I) measurableSet_Icc 0 t (G := 1) measurable_const
    have hW : Measurable fun X : Path =>
        ENNReal.ofReal (weight η d v ζ (I ∩ Icc 0 t) X ω) := by
      simpa only [Function.comp_def, id_eq, Pi.one_apply, one_mul] using
        hweight.comp (measurable_id.prodMk (measurable_const (a := ω)))
    have hratio : K ω E = ENNReal.ofReal (Real.exp (-F ω)) *
        restrictedMass η d v ζ I 0 t ν B ω := by
      rw [show K ω = _ from (by simpa only [zero_add] using hω :
        K ω = (bridge 0 t 0 0).withDensity (fun X =>
          ENNReal.ofReal (Real.exp (-F ω)) * ENNReal.ofReal (weight η d v ζ (I ∩ Icc 0 t) X ω))),
        withDensity_apply _ hE, restrictedMass, Kernel.const_apply, lintegral_dirac,
        lintegral_indicator hE, lintegral_const_mul _ hW]
    have hle : restrictedMass η d v ζ I 0 t ν B ω ≤ ENNReal.ofReal (Real.exp (G ω)) := by
      rw [← hmass, ← hexp 0 0]
      simpa only [twoEndedMass, zero_add] using
        (KPZ.Boxes.restricted_le_mass (η := η) (d := d) (v := v) (ξ := ζl) (I := I)
          (s := 0) (t := t) (ν := ν) (B := B) ω)
    have hh := hhalf.trans (hratio.le.trans (mul_le_mul_right hle _))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hh
    have hlog : Real.exp (-Real.log 2) ≤ Real.exp (-F ω + G ω) := by
      apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1
      rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ← one_div]
    have hA1 : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [hh]
    have hF : γ * t + (M + 1) * A < F ω := hmem.1
    change γ * t + M * A < G ω
    linarith only [Real.exp_le_exp.mp hlog, hA1, hlog2, hF]
  have hle : Q.real (H \ Bad) ≤ Q.real J :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hcover : Q.real H ≤ Q.real (H \ Bad) + Q.real Bad :=
    (measureReal_mono (by intro ω hω; by_cases hB : ω ∈ Bad <;> simp [hω, hB])).trans
      (measureReal_union_le _ _)
  have hfinal : q ≤ Q.real J := by change 2 * q ≤ Q.real H at hheight; linarith
  exact (ENNReal.ofReal_le_ofReal hfinal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

end KPZ
