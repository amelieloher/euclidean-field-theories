module

import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Proofs.Sec11.Units.Scale
public import Mathlib.Probability.IdentDistrib
import KPZ.Proofs.Foundations.CellCoupling
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Comparing the two origin heights by confinement to the shared noise cell.
The conditional escape estimate uses the sampled-path kernel as in Section 10's high-value proof. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Units

private theorem originLaw {η : Mollifier} {l : ℝ≥0∞} {d v t : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (ht : 2 ≤ t)
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ξ : NoiseSpace l → Ω → ℝ} {ζ : NoiseSpace l → W → ℝ}
    (hξ : IsWhiteNoise l ξ P) (hζ : IsWhiteNoise l ζ Q) :
    IdentDistrib (twoEndedHeight η d v ξ 0 t 0 0) (twoEndedHeight η d v ζ 0 t 0 0) P Q := by
  have ht' : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  have hp := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ 0 t ht').2.1 0 0
  have hq := (Foundations.twoEndedConvex η d v l hd hv hdl W Q ζ hζ 0 t ht').2.1 0 0
  have h := Foundations.twoEndedLaw η d v l hd hv hdl Ω P ξ hξ W Q ζ hζ 1
    (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => 0) (fun _ => ht')
  refine ⟨hp.aemeasurable, hq.aemeasurable, ?_⟩
  have he := congrArg (Measure.map fun a : Fin 1 → ℝ => a 0) h
  rw [Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hp),
    Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hq)] at he
  exact he

private theorem confined_fraction {η : Mollifier} {l : ℝ≥0∞} {d v t R C c z : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (ht : 2 ≤ t)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hR : z * Real.sqrt (t * twoEndedGrowthSize η d v P ξ t) ≤ R)
    (htail : sampledLaw η d v P ξ (Icc 1 (t - 1)) 0 t
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane))))
      {p | ∃ u ∈ Icc 0 t, z * Real.sqrt (t * twoEndedGrowthSize η d v P ξ t) <
        ‖p.2 u‖} ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ 2)))) :
    let M := restrictedMass η d v ξ (Icc 1 (t - 1)) 0 t
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) (Metric.closedBall 0 R)
    let F := twoEndedHeight η d v ξ 0 t 0 0
    ∃ B : Set Ω, P B ≤ 2 * ENNReal.ofReal (C * Real.exp (-(c * z ^ 2))) ∧
      ∀ᵐ ω ∂P, ω ∉ B →
        ENNReal.ofReal (Real.exp (F ω) / 2) ≤ M ω ∧ M ω ≤ ENNReal.ofReal (Real.exp (F ω)) := by
  let I := Icc 1 (t - 1)
  let E : Set Path := {X | ∀ u ∈ I ∩ Icc 0 t, X u ∈ Metric.closedBall 0 R}
  have hE : MeasurableSet E := measurableSet_setOf_mem_tube _ _ (fun _ => Metric.isClosed_closedBall)
  have ht' : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  obtain ⟨K, hK, hlaw, hfiber⟩ := SampledPath.sampledPath_fiber (η := η)
    (x := 0) (y := 0) hd hv hdl hξ.toIsWhiteNoise ht'
  let : IsMarkovKernel K := hK
  have hsub : (univ ×ˢ Eᶜ : Set (Ω × Path)) ⊆
      {p | ∃ u ∈ Icc 0 t, z * Real.sqrt (t * twoEndedGrowthSize η d v P ξ t) < ‖p.2 u‖} := by
    intro p hp
    have hn : ¬ ∀ u ∈ I ∩ Icc 0 t, p.2 u ∈ Metric.closedBall 0 R := hp.2
    push Not at hn
    obtain ⟨u, hu, hx⟩ := hn
    exact ⟨u, hu.2, hR.trans_lt (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)⟩
  have he := (measure_mono hsub).trans htail
  simp only [zero_add] at hlaw
  rw [hlaw, Measure.compProd_apply_prod MeasurableSet.univ hE.compl, setLIntegral_univ] at he
  let Bad : Set Ω := {ω | 1 / 2 ≤ K ω Eᶜ}
  have hB := (mul_meas_ge_le_lintegral (μ := P) (K.measurable_coe hE.compl) (1 / 2)).trans he
  have hB' := mul_le_mul_right hB (2 : ℝ≥0∞)
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul] at hB'
  refine ⟨Bad, by simpa only [Bad, one_div] using hB', ?_⟩
  have hmass := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise 0 t ht').1
  filter_upwards [hfiber, hmass] with ω hω hmassω hgood
  let F := twoEndedHeight η d v ξ 0 t 0 0 ω
  let M := restrictedMass η d v ξ I 0 t
    (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) (Metric.closedBall 0 R) ω
  change ENNReal.ofReal (Real.exp F / 2) ≤ M ∧ M ≤ ENNReal.ofReal (Real.exp F)
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ K ω E := by
    have hsum : K ω E + K ω Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
    have hlt : K ω Eᶜ < 1 / 2 := lt_of_not_ge hgood
    by_contra! hlt'
    have h := ENNReal.add_lt_add hlt' hlt
    rw [hsum, ← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)] at h
    exact (lt_irrefl _ h)
  have hw := Foundations.Measurability.measurable_factor η hd hv
    ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) hξ.measurable_uncurry
    (I := I) measurableSet_Icc 0 t (G := 1) measurable_const
  have hW : Measurable fun X : Path => ENNReal.ofReal (weight η d v ξ (I ∩ Icc 0 t) X ω) := by
    simpa only [Function.comp_def, id_eq, Pi.one_apply, one_mul] using
      hw.comp (measurable_id.prodMk (measurable_const (a := ω)))
  have hr : K ω E = ENNReal.ofReal (Real.exp (-F)) * M := by
    simp only [zero_add] at hω
    rw [hω, withDensity_apply _ hE]
    unfold M restrictedMass
    rw [Kernel.const_apply, lintegral_dirac, lintegral_indicator hE, lintegral_const_mul _ hW]
  constructor
  · have hh := mul_le_mul_right hhalf (ENNReal.ofReal (Real.exp F))
    rw [hr, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos F).le, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hh
    rwa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
      div_eq_mul_inv, ← one_div]
  · rw [← hmassω 0 0, twoEndedMass_eq]
    unfold M restrictedMass
    rw [Kernel.const_apply, lintegral_dirac]
    simp only [zero_add]
    exact lintegral_mono fun _ => indicator_le_self' (fun _ _ => zero_le) _

/-- Couple the origin heights with a uniform probability bound for a difference exceeding log 2.
The confinement condition uses both exit radii. -/
theorem couple_origin {η : Mollifier} {Cw : ℝ} :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (B : KernelScale Cw) (t : ℝ), 2 ≤ t →
    ∃ (W : Type) (_mW : MeasurableSpace W) (Q : Measure W) (_ : IsProbabilityMeasure Q)
      (F H : W → ℝ),
      IdentDistrib (twoEndedHeight η B.d B.v B.ξp 0 t 0 0) F B.Pp Q ∧
      IdentDistrib (twoEndedHeight η B.d B.v B.ξ 0 t 0 0) H B.P Q ∧
      ∀ z : ℝ, 0 ≤ z →
        z * Real.sqrt (t * B.size η t) ≤ B.side.toReal / 4 →
        z * Real.sqrt (t * twoEndedGrowthSize η B.d B.v B.P B.ξ t) ≤ B.side.toReal / 4 →
        Q {ω | Real.log 2 < |H ω - F ω|} ≤ 4 * ENNReal.ofReal (C * Real.exp (-(c * z ^ 2))) := by
  obtain ⟨C, c, hC, hc, htail⟩ := sampledPathTails
  refine ⟨C, c, hC, hc, ?_⟩
  intro B t ht
  have hs : 0 < B.side := lt_of_lt_of_le (by norm_num) B.side_ge
  have hd := B.window.d_pos
  have hv := B.window.v_pos.le
  have hdl := KernelEstimates.cutoff_le_side B
  obtain ⟨W, mW, Q, ζl, ζ, hQ, hζl, hζ, hcouple⟩ := Foundations.cellCoupling η B.side hs B.side_lt
  let : MeasurableSpace W := mW
  let : IsProbabilityMeasure Q := hQ
  let F := twoEndedHeight η B.d B.v ζ 0 t 0 0
  let H := twoEndedHeight η B.d B.v ζl 0 t 0 0
  have hp : IdentDistrib (twoEndedHeight η B.d B.v B.ξp 0 t 0 0) F B.Pp Q :=
    originLaw hd hv le_top ht B.whiteP.toIsWhiteNoise hζ.toIsWhiteNoise
  have hl : IdentDistrib (twoEndedHeight η B.d B.v B.ξ 0 t 0 0) H B.P Q :=
    originLaw hd hv hdl ht B.white.toIsWhiteNoise hζl.toIsWhiteNoise
  refine ⟨W, mW, Q, hQ, F, H, hp, hl, ?_⟩
  intro z hz hRp hRl
  have hpA : B.size η t = twoEndedGrowthSize η B.d B.v Q ζ t :=
    congrArg (fun x => 1 + Real.sqrt x) hp.variance_eq
  have hlA : twoEndedGrowthSize η B.d B.v B.P B.ξ t = twoEndedGrowthSize η B.d B.v Q ζl t :=
    congrArg (fun x => 1 + Real.sqrt x) hl.variance_eq
  rw [hpA] at hRp
  rw [hlA] at hRl
  have ht' : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  have hpt := (htail η B.d B.v ⊤ hd B.window.v_pos le_top W Q ζ hζ 0 t ht' 0 0).2 z hz
  have hlt := (htail η B.d B.v B.side hd B.window.v_pos hdl W Q ζl hζl 0 t ht' 0 0).2 z hz
  simp only [zero_add, sub_zero, sub_self, smul_zero, neg_mul] at hpt hlt
  obtain ⟨Jp, hpJ, hpconf⟩ := confined_fraction hd hv le_top ht hζ hRp hpt
  obtain ⟨Jl, hlJ, hlconf⟩ := confined_fraction hd hv hdl ht hζl hRl hlt
  let I := Icc 1 (t - 1)
  have hcoupled := hcouple B.d B.v hd hv hdl 0 t (by linarith) I
    (by classical
        refine ⟨{I}, ?_, by simp⟩
        intro S hS
        rw [Finset.mem_singleton.mp hS]
        exact ⟨ordConnected_Icc, isCompact_Icc.isBounded⟩) 0 0
  have hexp {a b : ℝ} (h : ENNReal.ofReal (Real.exp a / 2) ≤ ENNReal.ofReal (Real.exp b)) :
      a - b ≤ Real.log 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub] at h
    have hh := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos b).le).mp h)
    linarith only [hh]
  have hsub : ∀ᵐ ω ∂Q, ω ∈ {ω | Real.log 2 < |H ω - F ω|} → ω ∈ Jp ∪ Jl := by
    filter_upwards [hpconf, hlconf, hcoupled] with ω hpω hlω hEq hω
    by_contra h
    have hp' := hpω (fun hp => h (Or.inl hp))
    have hl' := hlω (fun hl => h (Or.inr hl))
    dsimp only [I] at hEq
    rw [hEq] at hl'
    have h1 := hexp (hp'.1.trans hl'.2)
    have h2 := hexp (hl'.1.trans hp'.2)
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith only [h1], h2⟩)) hω
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hpJ hlJ).trans_eq (by rw [← add_mul]; norm_num)))

end KPZ.Units
