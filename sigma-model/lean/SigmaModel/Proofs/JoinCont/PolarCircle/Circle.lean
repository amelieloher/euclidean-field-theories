module

public import SigmaModel.Statements.JoinCont.Polar
import SigmaModel.Proofs.JoinCont.PolarCircle.PolarEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # `JoinContCircle`, C1, P2:L4158–4219

A circle in the middle half of the annulus `r < ‖x‖ < e r` with small trace energy and small
energy on the band around it. Fubini bounds the mean of the band energy over the middle half,
and the sum of the two normalized quantities has integral at most `1/4` over an interval of
length `1/2`.
-/

public section

open MeasureTheory Set

namespace SigmaModel

namespace JoinContCircle

open JoinContPolarEnergy

variable {R c : ℝ} {v : JoinContField}

/-- Energy per unit logarithmic radius, frozen above the logarithmic radius `c`. -/
private noncomputable def energyAt (v : JoinContField) (c ρ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.exp (min ρ c) ^ 2 * insertionEnergyDensity v (joinPolar (min ρ c) θ)

/-- Trace energy, frozen above the logarithmic radius `c`. -/
private noncomputable def traceAt (v : JoinContField) (c ρ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖fderiv ℝ v (joinPolar (min ρ c) θ) (joinPolar (min ρ c) (θ + Real.pi / 2))‖ ^ 2

private theorem exp_min_le (hR : Real.exp c ≤ R) (ρ : ℝ) : Real.exp (min ρ c) ≤ R :=
  (Real.exp_le_exp.2 (min_le_right _ _)).trans hR

private theorem continuous_polar_min (c : ℝ) :
    Continuous fun p : ℝ × ℝ => joinPolar (min p.1 c) p.2 :=
  continuous_polar.comp ((continuous_fst.min continuous_const).prodMk continuous_snd)

private theorem continuous_energyAt (hv : JoinContRegular R v) (hR : Real.exp c ≤ R) :
    Continuous (energyAt v c) := by
  have h : Continuous fun p : ℝ × ℝ => insertionEnergyDensity v (joinPolar (min p.1 c) p.2) :=
    (joinCont_density_cont hv).comp_continuous (continuous_polar_min c) fun p =>
      polar_mem_region (exp_min_le hR p.1) p.2
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  exact ((Real.continuous_exp.comp (continuous_fst.min continuous_const)).pow 2).mul h

private theorem continuous_traceAt (hv : JoinContRegular R v) (hR : Real.exp c ≤ R) :
    Continuous (traceAt v c) := by
  have dv : ContinuousOn (fderiv ℝ v) (joinContRegion R) :=
    hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have h : Continuous fun p : ℝ × ℝ => fderiv ℝ v (joinPolar (min p.1 c) p.2) :=
    dv.comp_continuous (continuous_polar_min c) fun p =>
      polar_mem_region (exp_min_le hR p.1) p.2
  have q : Continuous fun p : ℝ × ℝ => joinPolar (min p.1 c) (p.2 + Real.pi / 2) :=
    (continuous_polar_min c).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  exact ((h.clm_apply q).norm).pow 2

private theorem energyAt_nonneg (v : JoinContField) (c ρ : ℝ) : 0 ≤ energyAt v c ρ :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ =>
    mul_nonneg (sq_nonneg _) (joinCont_density_nonneg _ _)

private theorem traceAt_le (hv : JoinContRegular R v) (hR : Real.exp c ≤ R) (ρ : ℝ) :
    traceAt v c ρ ≤ 2 * energyAt v c ρ := by
  have dv : ContinuousOn (fderiv ℝ v) (joinContRegion R) :=
    hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have cP : Continuous fun θ => joinPolar (min ρ c) θ :=
    (continuous_polar_min c).comp (continuous_const.prodMk continuous_id)
  have cQ : Continuous fun θ => joinPolar (min ρ c) (θ + Real.pi / 2) :=
    cP.comp (continuous_id.add continuous_const)
  have mem : ∀ θ, joinPolar (min ρ c) θ ∈ joinContRegion R := fun θ =>
    polar_mem_region (exp_min_le hR ρ) θ
  have cd := dv.comp_continuous cP mem
  have ce := (joinCont_density_cont hv).comp_continuous cP mem
  unfold traceAt energyAt
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by positivity)
    (((cd.clm_apply cQ).norm.pow 2).intervalIntegrable _ _)
    (((continuous_const.mul ce).const_mul 2).intervalIntegrable _ _) fun θ _ => ?_
  rw [exp_sq_mul_density]
  linarith [sq_nonneg ‖fderiv ℝ v (joinPolar (min ρ c) θ) (joinPolar (min ρ c) θ)‖]

private theorem traceAt_eq (hv : JoinContRegular R v) (hR : Real.exp c ≤ R) {ρ : ℝ}
    (hρ : ρ ≤ c) : traceAt v c ρ = joinTraceEnergy v ρ := by
  unfold traceAt joinTraceEnergy
  rw [min_eq_left hρ]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [angularDeriv_eq hv ((Real.exp_le_exp.2 hρ).trans hR)]

private theorem energy_annulus (hv : JoinContRegular R v) (hR : Real.exp c ≤ R) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ c) :
    joinContEnergy v (joinContAnnulus (Real.exp a) (Real.exp b)) =
      ∫ ρ in a..b, energyAt v c ρ := by
  have hsub : Metric.closedBall (0 : E2) (Real.exp b) ⊆ joinContRegion R :=
    Metric.closedBall_subset_ball (by linarith [(Real.exp_le_exp.2 hb).trans hR])
  unfold joinContEnergy
  rw [integral_annulus_logPolar hab ((joinCont_density_cont hv).mono hsub)]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  rw [uIcc_of_le hab] at hρ
  simp only [energyAt, min_eq_left (hρ.2.trans hb), smul_eq_mul]

/-- Fubini for a moving window of half width `w`. -/
private theorem window_le {f : ℝ → ℝ} (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x)
    {a b w l u : ℝ} (hab : a ≤ b) (hw : 0 ≤ w) (hl : l ≤ a - w) (hu : b + w ≤ u) :
    ∫ x in a..b, ∫ y in (x - w)..(x + w), f y ≤ 2 * w * ∫ y in l..u, f y := by
  have hww : -w ≤ w := by linarith
  have shift : ∀ x, ∫ y in (x - w)..(x + w), f y = ∫ t in Ioc (-w) w, f (x + t) := fun x => by
    rw [← intervalIntegral.integral_of_le hww, intervalIntegral.integral_comp_add_left,
      ← sub_eq_add_neg]
  have hc : Continuous (Function.uncurry fun x t : ℝ => f (x + t)) :=
    hf.comp (continuous_fst.add continuous_snd)
  have hint : Integrable (Function.uncurry fun x t : ℝ => f (x + t))
      ((volume.restrict (uIoc a b)).prod (volume.restrict (Ioc (-w) w))) := by
    rw [Measure.prod_restrict, uIoc_of_le hab]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := -w) (b := w)))).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [shift]
  rw [intervalIntegral_integral_swap hint, ← intervalIntegral.integral_of_le hww]
  have cont : Continuous fun t => ∫ x in a..b, f (x + t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x : ℝ => f (x + t)) (hf.comp (continuous_snd.add continuous_fst)) _ _
  refine (intervalIntegral.integral_mono_on hww (cont.intervalIntegrable _ _)
    (intervalIntegrable_const (c := ∫ y in l..u, f y)) fun t ht => ?_).trans_eq ?_
  · rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith [ht.1]) (by linarith)
      (by linarith [ht.2]) (ae_of_all _ f0) (hf.intervalIntegrable _ _)
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring

end JoinContCircle

open JoinContCircle in
/-- C1. A good circle in the middle half of the annulus. -/
theorem JoinContCircle.proof : JoinContCircle.Stmt := by
  intro R r B s hr hrR hB hs hs' v hv hE
  set l := Real.log r with hl
  have el : Real.exp l = r := Real.exp_log hr
  have eu : Real.exp (l + 1) = Real.exp 1 * r := by rw [Real.exp_add, el, mul_comm]
  have hR : Real.exp (l + 1) ≤ R := eu ▸ hrR
  set H := energyAt v (l + 1) with hH
  set T := traceAt v (l + 1) with hT
  have cH : Continuous H := continuous_energyAt hv hR
  have cT : Continuous T := continuous_traceAt hv hR
  have H0 : ∀ x, 0 ≤ H x := energyAt_nonneg v _
  have total : ∫ x in l..(l + 1), H x ≤ B := by
    rw [hH, ← energy_annulus hv hR (by linarith) le_rfl, el, eu]
    exact hE
  -- the band energy, as a continuous function of the radius
  set W : ℝ → ℝ := fun ρ => ∫ x in (ρ - 4 * s)..(ρ + 4 * s), H x with hW
  have cW : Continuous W := by
    have e : W = fun ρ => (∫ x in (0 : ℝ)..(ρ + 4 * s), H x) -
        ∫ x in (0 : ℝ)..(ρ - 4 * s), H x := by
      funext ρ
      exact (intervalIntegral.integral_interval_sub_left (cH.intervalIntegrable _ _)
        (cH.intervalIntegrable _ _)).symm
    have cp : Continuous fun y => ∫ x in (0 : ℝ)..y, H x :=
      intervalIntegral.continuous_primitive (fun _ _ => cH.intervalIntegrable _ _) _
    rw [e]
    exact (cp.comp (continuous_id.add continuous_const)).sub
      (cp.comp (continuous_id.sub continuous_const))
  have W0 : ∀ ρ, 0 ≤ W ρ := fun ρ =>
    intervalIntegral.integral_nonneg (by linarith) fun x _ => H0 x
  have hab : l + 1 / 4 ≤ l + 3 / 4 := by linarith
  -- the two means over the middle half
  have meanT : ∫ ρ in (l + 1 / 4)..(l + 3 / 4), T ρ ≤ 2 * B := by
    have h1 : ∫ ρ in (l + 1 / 4)..(l + 3 / 4), T ρ ≤
        ∫ ρ in (l + 1 / 4)..(l + 3 / 4), 2 * H ρ :=
      intervalIntegral.integral_mono_on hab (cT.intervalIntegrable _ _)
        ((cH.const_mul 2).intervalIntegrable _ _) fun ρ _ => traceAt_le hv hR ρ
    have h2 : ∫ ρ in (l + 1 / 4)..(l + 3 / 4), H ρ ≤ ∫ ρ in l..(l + 1), H ρ :=
      intervalIntegral.integral_mono_interval (by linarith) hab (by linarith)
        (ae_of_all _ H0) (cH.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h1
    linarith
  have meanW : ∫ ρ in (l + 1 / 4)..(l + 3 / 4), W ρ ≤ 8 * s * B := by
    have h := window_le cH H0 (w := 4 * s) (l := l) (u := l + 1) hab (by linarith)
      (by linarith) (by linarith)
    have h' := mul_le_mul_of_nonneg_left total (show 0 ≤ 2 * (4 * s) by linarith)
    exact (h.trans h').trans_eq (by ring)
  have B0 : 0 < B := by linarith
  have sB : 0 < 64 * s * B := by positivity
  -- a radius where the normalized sum is below one
  have good : ∃ ρ ∈ Icc (l + 1 / 4) (l + 3 / 4), T ρ / (16 * B) + W ρ / (64 * s * B) < 1 := by
    by_contra h
    push Not at h
    have cF : Continuous fun ρ => T ρ / (16 * B) + W ρ / (64 * s * B) :=
      (cT.div_const _).add (cW.div_const _)
    have low := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := (1 : ℝ))) (cF.intervalIntegrable _ _) h
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      ((cT.div_const _).intervalIntegrable _ _) ((cW.div_const _).intervalIntegrable _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_div, smul_eq_mul, mul_one] at low
    have a1 : (∫ ρ in (l + 1 / 4)..(l + 3 / 4), T ρ) / (16 * B) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have a2 : (∫ ρ in (l + 1 / 4)..(l + 3 / 4), W ρ) / (64 * s * B) ≤ 1 / 8 := by
      rw [div_le_iff₀ sB]
      linarith
    linarith
  obtain ⟨ρ, hρ, hlt⟩ := good
  have T0 : 0 ≤ T ρ := intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  have t1 : 0 ≤ T ρ / (16 * B) := div_nonneg T0 (by positivity)
  have w1 : 0 ≤ W ρ / (64 * s * B) := div_nonneg (W0 ρ) sB.le
  have hρc : ρ ≤ l + 1 := by linarith [hρ.2]
  refine ⟨ρ, hρ, ?_, ?_⟩
  · have h : T ρ / (16 * B) < 1 := by linarith
    rw [div_lt_one (by positivity)] at h
    rw [← traceAt_eq hv hR hρc]
    exact h.le
  · have h : W ρ / (64 * s * B) < 1 := by linarith
    rw [div_lt_one sB] at h
    rw [joinContBand, energy_annulus hv hR (by linarith) (by linarith [hρ.2])]
    exact h.le

end SigmaModel
