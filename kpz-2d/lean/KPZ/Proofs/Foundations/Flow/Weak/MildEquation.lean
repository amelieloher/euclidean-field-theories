module

public import KPZ.Statements.Foundations.Equation
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Weak.Drift
import KPZ.Proofs.Foundations.Flow.Weak.HeatTest
import KPZ.Proofs.Foundations.Flow.Weak.MildDrift
import KPZ.Proofs.Foundations.Flow.Weak.MildIntegral
import KPZ.Proofs.Foundations.Flow.Weak.MildLimit
import KPZ.Proofs.Foundations.Flow.Weak.MildProfile
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Weak.WeakEquation
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mild form of the flow equation

Use backward heat tests with positive terminal heat time in the weak identity.
Lattice unfolding gives planar convolutions. Dominated convergence removes the
regularization, and spatial continuity makes the identity simultaneous in space.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Laplacian Topology

namespace KPZ.Foundations

open HeightHeat

private theorem gradient_drift_periodic {l : ℝ≥0∞} {u : Height}
    (hu : IsPeriodic l u) (w : ℝ) :
    IsPeriodic l (fun x => ‖fderiv ℝ u x‖ ^ 2 - w) := by
  intro a ha x
  have he : (fun y => u (y + a)) = (u : Plane → ℝ) := funext (hu a ha)
  have hc := fderiv_comp_add_right (𝕜 := ℝ) (x := x) (f := u) a
  rw [he] at hc
  change ‖fderiv ℝ u (x + a)‖ ^ 2 - w = _
  rw [← hc]

private theorem gradient_drift_abs {u : Height} {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ u x‖ ^ 2 ≤ B) (w : ℝ) (x : Plane) :
    |‖fderiv ℝ u x‖ ^ 2 - w| ≤ B + |w| := by
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg ‖fderiv ℝ u x‖)]
  exact add_le_add_left (hB x) _

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

private theorem regularized_mild (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r t : ℝ} (hsr : s < r) (hrt : r < t) (h : Ω → Height) (hh : Measurable h)
    (hp : ∀ᵐ ω ∂P, IsPeriodic l (h ω))
    (hind : Indep (MeasurableSpace.comap h inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P)
    {B : ℝ × Ω → ℝ}
    (hB : ∀ᵐ ω ∂P, ∀ᵐ q ∂volume.restrict (Icc r t),
      let u := flow η d v ξ s q (h ω) ω
      IsPeriodic l u ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ x, ‖fderiv ℝ u x‖ ^ 2 ≤ B (q, ω))
    {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    let m := periodize l (rescale d η)
    let w := pairPotential η d v 0
    ∃ G : NoiseSpace l,
      G =ᵐ[spaceTimeMeasure l] (fun p => (Icc r t).indicator 1 p.1 * Real.sqrt v *
        heatAverage (t + ε - p.1) (fun y => m (y - p.2)) x) ∧
      ∀ᵐ ω ∂P, heatAverage ε (flow η d v ξ s t (h ω) ω) x =
        heatAverage (t + ε - r) (flow η d v ξ s r (h ω) ω) x +
        (∫ q in r..t, heatAverage (t + ε - q)
          (fun y => ‖fderiv ℝ (flow η d v ξ s q (h ω) ω) y‖ ^ 2 - w) x) / 2 + ξ G ω := by
  dsimp only
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let m := periodize l (rescale d η)
  have hmc : Continuous m := Profile.continuous_periodized_rescale η hl hd
  have hmp : IsPeriodic l m := fun a ha y => WeightAux.periodize_add_lattice l _ y ha
  obtain ⟨Cm, hCm⟩ := Tools.bounded_of_periodic hl hlt (h := ⟨m, hmc⟩) hmp
  obtain ⟨φ, hφ, hφp, hφeq, hPDE⟩ := flowMild_heat_test hl hlt t hε x
  obtain ⟨G, hG, hweak⟩ := flowWeak_of h1 h2 η d v l hd hv hdl hlt Ω P ξ hξ s r t hsr hrt.le
    h hh hp hind φ hφ hφp
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [hG] with p hGp
    by_cases hpt : p.1 ∈ Icc r t
    · simp_rw [hφeq p.1 hpt.2] at hGp
      have htq : 0 < t + ε - p.1 := by linarith [hpt.2]
      have hp' : IsPeriodic l (fun y => m (y - p.2)) := fun a ha y => by
        dsimp only
        rw [show y + a - p.2 = (y - p.2) + a by abel, hmp a ha]
      have hfm : Measurable (fun y => m (y - p.2)) :=
        hmc.measurable.comp (measurable_id.sub_const p.2)
      have hu := (flowMild_heat_unfold hl hlt htq x hfm hp' (fun y => hCm (y - p.2))).2
      rw [hGp]
      exact congrArg (fun z : ℝ => (Icc r t).indicator 1 p.1 * Real.sqrt v * z) hu
    · simp only [hGp, indicator_of_notMem hpt, zero_mul]
  · have hsr' := hsr.le
    have hst' := hsr'.trans hrt.le
    have hper (q : ℝ) (hq : s ≤ q) := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s q hq).2.2.1
    filter_upwards [hweak, hp, hper r hsr', hper t hst', hB] with ω hw hpω hrω htω hBω
    let H (q : ℝ) := flow η d v ξ s q (h ω) ω
    let w := pairPotential η d v 0
    obtain ⟨Cr, hCr⟩ := Tools.bounded_of_periodic hl hlt (hrω _ hpω).1
    obtain ⟨Ct, hCt⟩ := Tools.bounded_of_periodic hl hlt (htω _ hpω).1
    have hir := (flowMild_heat_unfold hl hlt (by linarith : 0 < t + ε - r) x
      (H r).continuous.measurable (hrω _ hpω).1 hCr).2
    have hit := (flowMild_heat_unfold hl hlt hε x
      (H t).continuous.measurable (htω _ hpω).1 hCt).2
    have htime :
        (∫ q in r..t, ∫ y in cell l,
          (fderiv ℝ φ (q, y) (1, 0) + (Δ fun z => φ (q, z)) y / 2) * H q y +
            φ (q, y) * (‖fderiv ℝ (H q) y‖ ^ 2 - w) / 2) =
        (∫ q in r..t, heatAverage (t + ε - q)
          (fun y => ‖fderiv ℝ (H q) y‖ ^ 2 - w) x) / 2 := by
      rw [← intervalIntegral.integral_div, intervalIntegral.integral_of_le hrt.le,
        intervalIntegral.integral_of_le hrt.le, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc r t) measurableSet_Icc, hBω]
        with q hq ⟨hqp, hqs, hqb⟩
      have htq : 0 < t + ε - q := by linarith [hq.2]
      have hfm : Measurable (fun y => ‖fderiv ℝ (H q) y‖ ^ 2 - w) :=
        (((hqs.continuous_fderiv (by simp)).norm.pow 2).sub continuous_const).measurable
      have hfold := (flowMild_heat_unfold hl hlt htq x hfm (gradient_drift_periodic hqp w)
        (gradient_drift_abs hqb w)).2
      have he (y : Plane) : fderiv ℝ φ (q, y) (1, 0) + (Δ fun z => φ (q, z)) y / 2 = 0 :=
        hPDE q hq.2 y
      simp only [he, zero_mul, zero_add]
      simp_rw [hφeq q hq.2]
      rw [integral_div, hfold]
    have hfirst : (∫ y in cell l, φ (t, y) * H t y) = heatAverage ε (H t) x := by
      simp_rw [hφeq t le_rfl, add_sub_cancel_left]
      exact hit
    have hstart : (∫ y in cell l, φ (r, y) * H r y) = heatAverage (t + ε - r) (H r) x := by
      simp_rw [hφeq r hrt.le]
      exact hir
    change (∫ y in cell l, φ (t, y) * H t y) =
      (∫ y in cell l, φ (r, y) * H r y) + ξ G ω + _ at hw
    rw [hfirst, hstart, htime] at hw
    linarith only [hw]

private noncomputable def spatialDrift (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) (h : Ω → Height) (ω : Ω) (p : ℝ × Plane) : ℝ :=
  ‖fderiv ℝ (flow η d v ξ s (max p.1 s) (h ω) ω) p.2‖ ^ 2 - pairPotential η d v 0

private theorem spatialDrift_measurable (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : Measurable (Function.uncurry ξ)) (s : ℝ) (h : Ω → Height) (ω : Ω) :
    Measurable (spatialDrift η d v ξ s h ω) := by
  have hf := flowWeak_measurable_clamped_flow (ξ := ξ) η hd hv hdl hξ s
  have harg : Measurable (fun p : ℝ × Plane => ((p.1, h ω), ω)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_const
  have hm := (((flowWeak_measurable_fderiv.comp ((hf.comp harg).prodMk measurable_snd)).norm).pow_const 2)
  exact hm.sub_const _

/-- The flow has the mild form with the heat-convolved white-noise test. -/
public theorem flowMild_of (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt) : FlowMild.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ s r t hsr hrt h hh hp hind
  obtain ⟨g, hgs, hg⟩ := flowMild_smooth_profile (v := v) η hd hdl hlt r t
  refine ⟨g, hg, ?_⟩
  let H (q : ℝ) (ω : Ω) := flow η d v ξ s q (h ω) ω
  let w := pairPotential η d v 0
  let T : Measure ℝ := volume.restrict (Icc r t)
  let m := periodize l (rescale d η)
  let R (ω : Ω) (p : ℝ × Plane) :=
    ∫ q, heatAverage (t + max p.1 0 - q) (fun y => spatialDrift η d v ξ s h ω (q, y)) p.2 ∂T
  let Z (x : Plane) (ω : Ω) := H t ω x - heatAverage (t - r) (H r ω) x - R ω (0, x) / 2
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hmc : Continuous m := Profile.continuous_periodized_rescale η hl hd
  have hmp : IsPeriodic l m := fun a ha y => WeightAux.periodize_add_lattice l _ y ha
  obtain ⟨C, hC⟩ := Tools.bounded_of_periodic hl hlt (h := ⟨m, hmc⟩) hmp
  obtain ⟨B, _, hB⟩ := flowMild_drift_bound η hd hv hdl hlt hξ h1 h2 (t := t) hsr hh hp
  have hper (q : ℝ) (hq : s ≤ q) : ∀ᵐ ω ∂P, IsPeriodic l (H q ω) := by
    filter_upwards [(h2 η d v l hd hv hdl hlt Ω P ξ hξ s q hq).2.2.1, hp] with ω hω hpω
    exact (hω _ hpω).1
  have htime : ∀ᵐ q ∂T, q ∈ Icc r t := ae_restrict_mem measurableSet_Icc
  have hR : ∀ᵐ ω ∂P, Continuous (R ω) := by
    filter_upwards [hB] with ω ⟨hBi, hBω⟩
    refine flowMild_continuous_integral (B := fun q => B (q, ω) + |w|)
      (spatialDrift_measurable η hd hv hdl hξ.measurable_uncurry s h ω)
      (hBi.add (integrableOn_const (C := |w|) isCompact_Icc.measure_lt_top.ne)) ?_
    filter_upwards [htime, hBω] with q hq ⟨_, hsm, hb⟩
    have hsq := hsr.le.trans hq.1
    refine ⟨?_, fun y => ?_⟩
    · simp only [spatialDrift, max_eq_left hsq]
      exact (((hsm.continuous_fderiv (by simp)).norm).pow 2).sub continuous_const
    · simpa only [spatialDrift, w, max_eq_left hsq] using gradient_drift_abs hb w y
  have htimeEq (ω : Ω) (a : ℝ) (ha : 0 ≤ a) (x : Plane) :
      R ω (a, x) = ∫ q in r..t, heatAverage (t + a - q)
        (fun y => ‖fderiv ℝ (H q ω) y‖ ^ 2 - w) x := by
    rw [intervalIntegral.integral_of_le hrt.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [htime] with q hq
    simp only [max_eq_left ha, spatialDrift, H, w, max_eq_left (hsr.le.trans hq.1)]
  have heach (x : Plane) : Z x =ᵐ[P] ξ (g x) := by
    let a (n : ℕ) := ((n : ℝ) + 1)⁻¹
    have ha (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
    have ha₀ : Tendsto a atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ =>
        le_add_of_nonneg_right (a := (n : ℝ)) zero_le_one) tendsto_natCast_atTop_atTop)
    choose G hG hreg using fun n =>
      regularized_mild η hd hv hdl hlt hξ h1 h2 hsr hrt h hh hp hind
        (hB.mono fun _ hw => hw.2) (ha n) x
    have hGlim := flowMild_noise_limit hl hlt hmc hC ha ha₀ x (hg x) hG
    apply flowMild_noise_limit_ae hξ.toIsWhiteNoise hGlim
    filter_upwards [ae_all_iff.2 hreg, hper r hsr.le, hper t (hsr.le.trans hrt.le), hR]
      with ω hregω hpr hpt hRω
    obtain ⟨Cr, hCr⟩ := Tools.bounded_of_periodic hl hlt hpr
    obtain ⟨Ct, hCt⟩ := Tools.bounded_of_periodic hl hlt hpt
    have ht₀ := flowMild_heat_tendsto_zero (H t ω).continuous hCt ha ha₀ x
    have hrtime : Tendsto (fun n => t + a n - r) atTop (𝓝 (t - r)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add ha₀).sub_const r
    have hr₀ := flowMild_heat_tendsto (H r ω).continuous hCr (sub_pos.mpr hrt)
      (fun n => by linarith [ha n]) hrtime x
    have hR₀ := (hRω.continuousAt (x := (0, x))).tendsto.comp
      (ha₀.prodMk_nhds (tendsto_const_nhds (x := x)))
    have he (n : ℕ) : ξ (G n) ω = heatAverage (a n) (H t ω) x -
        heatAverage (t + a n - r) (H r ω) x - R ω (a n, x) / 2 := by
      have hw := hregω n
      rw [htimeEq ω (a n) (ha n).le x]
      linarith only [hw]
    simp_rw [he]
    exact (ht₀.sub hr₀).sub (hR₀.div_const 2)
  let L : (Fin 2 → ℝ) ≃L[ℝ] Plane :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have hξc : ∀ᵐ ω ∂P, Continuous (fun x => ξ (g x) ω) := by
    have hc := hξ.continuous_smooth 2 (g ∘ L) (hgs.comp L.contDiff)
    filter_upwards [hc] with ω hw
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hw.comp L.symm.continuous
  obtain ⟨z, hz⟩ := exists_dense_seq Plane
  filter_upwards [ae_all_iff.2 (fun n => heach (z n)), hξc, hR, hper r hsr.le]
    with ω hzω hξω hRω hpr
  obtain ⟨Cr, hCr⟩ := Tools.bounded_of_periodic hl hlt hpr
  obtain ⟨V, hV, _, hVe⟩ := flowMild_heat_extension (H r ω).continuous hCr
  have hs : Continuous (fun x => heatAverage (t - r) (H r ω) x) := by
    simp_rw [← hVe (t - r) (sub_pos.mpr hrt)]
    exact hV.comp (continuous_const.prodMk continuous_id)
  have hZc : Continuous (fun x => Z x ω) :=
    ((H t ω).continuous.sub hs).sub ((hRω.comp (continuous_const.prodMk continuous_id)).div_const 2)
  intro x
  have he : Z x ω = ξ (g x) ω := hz.induction_on x (isClosed_eq hZc hξω) hzω
  dsimp only [Z] at he
  rw [htimeEq ω 0 le_rfl x, add_zero] at he
  change H t ω x = heatAverage (t - r) (H r ω) x +
    (∫ q in r..t, heatAverage (t - q) (fun y => ‖fderiv ℝ (H q ω) y‖ ^ 2 - w) x) / 2 + ξ (g x) ω
  linarith only [he]

end KPZ.Foundations
