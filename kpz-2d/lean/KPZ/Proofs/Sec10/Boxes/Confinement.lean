module

public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.CellCoupling
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Confinement and laws for the point estimate in Lemma 10.2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Boxes

public theorem eval_law {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω → ℝ} {g : Ω' → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h : P.map (fun ω (_ : Fin 1) => f ω) = Q.map (fun ω (_ : Fin 1) => g ω)) :
    P.map f = Q.map g := by
  have he := congrArg (Measure.map fun a : Fin 1 → ℝ => a 0) h
  rw [Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hf),
    Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hg)] at he
  exact he

public theorem cutoff_exists {C c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∃ L : ℝ, 1 ≤ L ∧ 2 * (C * Real.exp (-(c * L ^ 2))) ≤ q := by
  have hlim : Tendsto (fun L : ℝ => 2 * (C * Real.exp (-(c * L)))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := C)).mul h)
  obtain ⟨L, hL, hsmall⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually (gt_mem_nhds hq))).exists
  refine ⟨Real.sqrt L, Real.le_sqrt_of_sq_le (by simpa using hL), ?_⟩
  rw [Real.sq_sqrt (by linarith)]
  exact hsmall.le

public theorem restricted_le_mass {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ} {I : Set ℝ}
    {s t : ℝ} {ν : Kernel Ω (Plane × Plane)} {B : Set Plane} (ω : Ω) :
    restrictedMass η d v ξ I s t ν B ω ≤ mass η d v ξ I s t ν ω := by
  classical
  exact lintegral_mono fun _ => lintegral_mono fun _ => indicator_le_self' (fun _ _ => zero_le) _

/-- Confinement loses at most `log 2` in the coupled heights off a small event. -/
public theorem coupled_lower (η : Mollifier) {l : ℝ≥0∞}
    {W : Type} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
    (ζl : NoiseSpace l → W → ℝ) (ζ : NoiseSpace ⊤ → W → ℝ)
    (hζl : IsRegularWhiteNoise l ζl Q) (hζ : IsRegularWhiteNoise ⊤ ζ Q)
    {d v t L q : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (ht2 : 2 ≤ t)
    (hkr : L * growthRadius η d v Q ζ t ≤ l.toReal / 4)
    (htail : sampledLaw η d v Q ζ (Icc 1 (t - 1)) 0 t
        (Kernel.const W (Measure.dirac ((0 : Plane), (0 : Plane))))
      {p | ∃ r ∈ Icc 0 t, L * growthRadius η d v Q ζ t < ‖p.2 r‖} ≤ ENNReal.ofReal q)
    (hq : 0 ≤ q)
    (hcouple : ∀ I : Set ℝ, IsActiveSet I →
      restrictedMass η d v ζl I 0 t (Kernel.const W (Measure.dirac ((0 : Plane), (0 : Plane))))
        (Metric.closedBall 0 (l.toReal / 4)) =ᵐ[Q]
      restrictedMass η d v ζ I 0 t (Kernel.const W (Measure.dirac ((0 : Plane), (0 : Plane))))
        (Metric.closedBall 0 (l.toReal / 4))) :
    ∃ Bad : Set W, MeasurableSet Bad ∧ Q.real Bad ≤ 2 * q ∧
      ∀ᵐ ω ∂Q, ω ∉ Bad →
        twoEndedHeight η d v ζ 0 t 0 0 ω - Real.log 2 ≤
          twoEndedHeight η d v ζl 0 t 0 0 ω := by
  have ht0 : (0 : ℝ) + 2 ≤ t := by simpa using ht2
  let F := twoEndedHeight η d v ζ 0 t 0 0
  let G := twoEndedHeight η d v ζl 0 t 0 0
  let B := Metric.closedBall (0 : Plane) (l.toReal / 4)
  let I := Icc 1 (t - 1)
  let ν := Kernel.const W (Measure.dirac ((0 : Plane), (0 : Plane)))
  let E : Set Path := {X | ∀ r ∈ I ∩ Icc 0 t, X r ∈ B}
  have hE : MeasurableSet E := measurableSet_setOf_mem_tube _ _ (fun _ => Metric.isClosed_closedBall)
  have hG := Foundations.twoEndedConvex η d v l hd hv hdl W Q ζl hζl.toIsWhiteNoise 0 t ht0
  have hsubset : (univ ×ˢ Eᶜ : Set (W × Path)) ⊆
      {p | ∃ r ∈ Icc 0 t, L * growthRadius η d v Q ζ t < ‖p.2 r‖} := by
    intro p hp
    have hn : ¬ ∀ r ∈ I ∩ Icc 0 t, p.2 r ∈ B := hp.2
    push Not at hn
    obtain ⟨r, hr, hB⟩ := hn
    exact ⟨r, hr.2, hkr.trans_lt (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hB)⟩
  obtain ⟨K, hK, hlaw, hfiber⟩ := SampledPath.sampledPath_fiber (η := η)
    (x := 0) (y := 0) hd hv le_top hζ.toIsWhiteNoise ht0
  let : IsMarkovKernel K := hK
  have hbound := (measure_mono hsubset).trans htail
  simp only [zero_add] at hlaw
  rw [hlaw, Measure.compProd_apply_prod MeasurableSet.univ hE.compl, setLIntegral_univ] at hbound
  let Bad : Set W := {ω | 1 / 2 ≤ K ω Eᶜ}
  have hbad : Q.real Bad ≤ 2 * q := by
    have hmark := mul_meas_ge_le_lintegral (μ := Q) (K.measurable_coe hE.compl) (1 / 2)
    have hh := ENNReal.toReal_mono (by simp) (hmark.trans hbound)
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hq] at hh
    change 1 / 2 * Q.real Bad ≤ _ at hh
    linarith only [hh]
  have hcoupled := hcouple I (by
    classical
    refine ⟨{I}, ?_, by simp⟩
    intro S hS
    rw [Finset.mem_singleton.mp hS]
    exact ⟨ordConnected_Icc, isCompact_Icc.isBounded⟩)
  have hsub : ∀ᵐ ω ∂Q, ω ∉ Bad → F ω - Real.log 2 ≤ G ω := by
    filter_upwards [hfiber, hcoupled, hG.1] with ω hω hmass hexp hmem
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ K ω E := by
      have hsum : K ω E + K ω Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
      have hlt : K ω Eᶜ < 1 / 2 := lt_of_not_ge hmem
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
        (restricted_le_mass (η := η) (d := d) (v := v) (ξ := ζl) (I := I)
          (s := 0) (t := t) (ν := ν) (B := B) ω)
    have hh := hhalf.trans (hratio.le.trans (mul_le_mul_right hle _))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hh
    have hlog : Real.exp (-Real.log 2) ≤ Real.exp (-F ω + G ω) := by
      apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1
      rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ← one_div]
    linarith only [Real.exp_le_exp.mp hlog]
  refine ⟨Bad, ?_, hbad, hsub⟩
  exact measurableSet_le measurable_const (K.measurable_coe hE.compl)

end KPZ.Boxes
