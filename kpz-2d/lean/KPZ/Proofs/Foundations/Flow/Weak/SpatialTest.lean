module

public import KPZ.Statements.Foundations.Kernel
public import KPZ.Proofs.Foundations.Flow.Weak.NoiseTest
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Weak.PeriodicTest
import KPZ.Proofs.Foundations.Flow.Weak.Drift
import KPZ.Proofs.Foundations.Flow.Weak.WeightedNoise
import KPZ.Proofs.Foundations.Flow.Weak.Slab
import KPZ.Proofs.Foundations.Flow.Weak.SmoothingInput
import KPZ.Proofs.Foundations.Flow.Weak.TestedPoint
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Flow.Basic.Cell

/-!
# The weak identity for deterministic initial heights

Integrate the pointwise time test on the cell and transfer the Laplacian
using periodic integration by parts.
-/

open Filter MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal Laplacian

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

public theorem flowWeak_spatialLap_continuous {φ : ℝ × Plane → ℝ} (hφ : ContDiff ℝ 3 φ) :
    Continuous (fun p : ℝ × Plane => (Δ fun y => φ (p.1, y)) p.2) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let j : Plane →L[ℝ] ℝ × Plane := ContinuousLinearMap.inr ℝ ℝ Plane
  have he (p : ℝ × Plane) :
      (Δ fun y => φ (p.1, y)) p.2 = ∑ i, iteratedFDeriv ℝ 2 φ p ![j (e i), j (e i)] := by
    let f : ℝ × Plane → ℝ := fun q => φ ((p.1, 0) + q)
    have hc : ContDiff ℝ 3 f := hφ.comp (contDiff_const.add contDiff_id)
    have hd := j.iteratedFDeriv_comp_right hc p.2 (i := 2) (by norm_num)
    have hf : f ∘ j = fun y => φ (p.1, y) := by
      funext y
      simp [f, j]
    rw [hf] at hd
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    dsimp only
    rw [hd]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hq : (p.1, (0 : Plane)) + j p.2 = p := by simp [j]
    have hD := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := φ) 2 (p.1, (0 : Plane)) (j p.2)
    change iteratedFDeriv ℝ 2 f (j p.2) = iteratedFDeriv ℝ 2 φ ((p.1, 0) + j p.2) at hD
    rw [hD, hq]
    apply congrArg (iteratedFDeriv ℝ 2 φ p)
    funext k
    fin_cases k <;> rfl
  simp_rw [he]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_eval_const _).comp (hφ.continuous_iteratedFDeriv (by norm_num))

private theorem continuous_lap {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (hf.continuous_iteratedFDeriv (by norm_num))

private theorem slab_mul {r t : ℝ} (hl : 0 < l) (hlt : l < ⊤)
    {f k : ℝ × Plane → ℝ} (hf : Continuous f)
    (hk : Integrable k ((volume.restrict (Icc r t)).prod (volume.restrict (cell l)))) :
    Integrable (fun p => f p * k p) ((volume.restrict (Icc r t)).prod (volume.restrict (cell l))) := by
  have hK := (isCompact_Icc (a := r) (b := t)).prod (isCompact_closedBall (0 : Plane) l.toReal)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine (hk.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hk.1) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (s := Icc r t) measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (KPZ.Maps.measurableSet_cell l))] with p ht hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC p ⟨ht, KPZ.cell_subset_ball hl hlt hx⟩) (norm_nonneg _)

/-- Weak equation for each deterministic periodic start, with a noise test common to
all initial heights. -/
public theorem flowWeak_deterministic (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r t : ℝ} (hsr : s < r) (hrt : r ≤ t) {φ : ℝ × Plane → ℝ}
    (hφ : ContDiff ℝ 3 φ) (hφp : ∀ q, IsPeriodic l fun x => φ (q, x)) :
    ∃ g : NoiseSpace l,
      g =ᵐ[spaceTimeMeasure l] (fun p => (Icc r t).indicator 1 p.1 * Real.sqrt v *
        ∫ x in cell l, φ (p.1, x) * periodize l (rescale d η) (x - p.2)) ∧
      ∀ h : Height, IsPeriodic l h → ∀ᵐ ω ∂P,
        (∫ x in cell l, φ (t, x) * flow η d v ξ s t h ω x) =
          (∫ x in cell l, φ (r, x) * flow η d v ξ s r h ω x) + ξ g ω +
          ∫ q in r..t, ∫ x in cell l,
            (flowWeakTimeDeriv φ (q, x) + (Δ fun y => φ (q, y)) x / 2) *
              flow η d v ξ s q h ω x +
            φ (q, x) * (‖fderiv ℝ (flow η d v ξ s q h ω) x‖ ^ 2 - pairPotential η d v 0) / 2 := by
  obtain ⟨g, hg, hn⟩ := flowWeak_test_noise hξ.toIsWhiteNoise η hd hv hdl hlt hrt hφ
  refine ⟨g, hg, fun h hp => ?_⟩
  let T : Measure ℝ := volume.restrict (Icc r t)
  let X : Measure Plane := volume.restrict (cell l)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let : IsFiniteMeasure T := ⟨by
    dsimp only [T]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure X := KPZ.isFiniteMeasure_cell hl hlt
  let H (q : ℝ) (ω : Ω) := flow η d v ξ s q h ω
  let Hc (q : ℝ) (ω : Ω) := H (max q s) ω
  let w := pairPotential η d v 0
  let b (q : ℝ) (x : Plane) (ω : Ω) := flowWeakDrift w (Hc q ω, x)
  let c (q : ℝ) (x : Plane) (ω : Ω) := (‖fderiv ℝ (Hc q ω) x‖ ^ 2 - w) / 2
  let D (p : ℝ × Plane) := flowWeakTimeDeriv φ p
  let L (p : ℝ × Plane) := (Δ fun y => φ (p.1, y)) p.2
  let n (q : ℝ) (x : Plane) (ω : Ω) := noiseField η d v ξ r q x ω
  let F (p : (ℝ × Plane) × Ω) :=
    D p.1 * (Hc p.1.1 p.2 p.1.2 - n p.1.1 p.1.2 p.2) + φ p.1 * b p.1.1 p.1.2 p.2
  let G (p : (ℝ × Plane) × Ω) :=
    (D p.1 + L p.1 / 2) * Hc p.1.1 p.2 p.1.2 + φ p.1 * c p.1.1 p.1.2 p.2
  have hHm := flowWeak_measurable_height_slab (ξ := ξ) η hd hv hdl hξ.measurable_uncurry s
    (measurable_const (a := h) : Measurable (fun _ : Ω => h))
  change Measurable (fun p : (ℝ × Plane) × Ω => Hc p.1.1 p.2) at hHm
  have hHm' : Measurable (fun p : (ℝ × Plane) × Ω => Hc p.1.1 p.2 p.1.2) :=
    continuous_eval.measurable.comp (hHm.prodMk measurable_fst.snd)
  have hnprof := (flowWeak_continuous_const_profile η hd hv hl r).measurable
  have hnmeas := hξ.measurable_uncurry.comp (hnprof.prodMap (measurable_id (α := Ω)))
  have hnm : Measurable (fun p : (ℝ × Plane) × Ω => n p.1.1 p.1.2 p.2) := by
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, Function.uncurry, n, noiseField] using hnmeas
  have hbm : Measurable (fun p : (ℝ × Plane) × Ω => b p.1.1 p.1.2 p.2) :=
    (flowWeak_measurable_drift _).comp (hHm.prodMk measurable_fst.snd)
  have hdm := (flowWeak_measurable_fderiv.comp (hHm.prodMk measurable_fst.snd)).norm.pow_const 2
  have hcm : Measurable (fun p : (ℝ × Plane) × Ω => c p.1.1 p.1.2 p.2) :=
    (hdm.sub_const w).div_const 2
  have hDm : Continuous D := flowWeak_timeDeriv_continuous hφ
  have hLm : Continuous L := flowWeak_spatialLap_continuous hφ
  have hFm : Measurable F :=
    ((hDm.measurable.comp measurable_fst).mul (hHm'.sub hnm)).add
      ((hφ.continuous.measurable.comp measurable_fst).mul hbm)
  have hGm : Measurable G :=
    (((hDm.add (hLm.div_const 2)).measurable.comp measurable_fst).mul hHm').add
      ((hφ.continuous.measurable.comp measurable_fst).mul hcm)
  have harg (q : ℝ) : Measurable (fun p : Plane × Ω => ((q, p.1), p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have htmeas (q : ℝ) : Measurable (fun p : Plane × Ω => Hc q p.2 p.1) :=
    hHm'.comp (harg q)
  have hwmeas := hnm.comp (harg t)
  change Measurable (fun p : Plane × Ω => n t p.1 p.2) at hwmeas
  have hiarg : Measurable (fun p : (Plane × Ω) × ℝ => ((p.2, p.1.1), p.1.2)) :=
    (measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd
  have him := hFm.comp hiarg
  have hintegral := (him.stronglyMeasurable.integral_prod_right' (ν := T)).measurable
  simp only [Function.comp_def] at hintegral
  let e (q : ℝ) (p : Plane × Ω) := φ (q, p.1) * Hc q p.2 p.1
  let en (p : Plane × Ω) := φ (t, p.1) * n t p.1 p.2
  let etime (p : Plane × Ω) := ∫ q, F ((q, p.1), p.2) ∂T
  let rhs (p : Plane × Ω) := e r p + en p + etime p
  have hpoint : ∀ᵐ ω ∂P, ∀ᵐ x ∂X, e t (x, ω) = rhs (x, ω) := by
    have hφt : Measurable (fun p : Plane × Ω => φ (t, p.1)) :=
      hφ.continuous.measurable.comp (measurable_const.prodMk measurable_fst)
    have hφr : Measurable (fun p : Plane × Ω => φ (r, p.1)) :=
      hφ.continuous.measurable.comp (measurable_const.prodMk measurable_fst)
    have hleft : Measurable (e t) := hφt.mul (htmeas t)
    have hright : Measurable rhs := ((hφr.mul (htmeas r)).add (hφt.mul hwmeas)).add hintegral
    have hm : MeasurableSet {p : Plane × Ω | e t p = rhs p} := measurableSet_eq_fun hleft hright
    apply (Measure.ae_ae_comm (μ := X) (ν := P) hm).mp
    apply Eventually.of_forall
    intro x
    have hDcont : Continuous (fun q => D (q, x)) := hDm.comp (continuous_id.prodMk continuous_const)
    have hDspec : ∀ q, HasDerivAt (fun u => φ (u, x)) (D (q, x)) q :=
      fun q => flowWeak_timeDeriv_spec hφ q x
    have htest := flowWeak_tested_point (ξ := ξ) η hd hv hdl hlt hξ h1 h2 hsr hrt hp x hDspec hDcont
    filter_upwards [htest] with ω hω
    dsimp only [rhs, e, en, etime, Hc, T]
    rw [max_eq_left hsr.le, max_eq_left (hsr.le.trans hrt),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrt]
    rw [hω]
    congr 1
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hrt] at hq
    simp only [F, Hc, b, H, n, D, w, max_eq_left (hsr.le.trans hq.1)]
  let J (p : (ℝ × Plane) × Ω) := F p + D p.1 * n p.1.1 p.1.2 p.2
  have hJm : Measurable J := hFm.add ((hDm.measurable.comp measurable_fst).mul hnm)
  have htransfer : ∀ᵐ ω ∂P, ∀ᵐ q ∂T,
      (∫ x, J ((q, x), ω) ∂X) = ∫ x, G ((q, x), ω) ∂X := by
    have hm (U : (ℝ × Plane) × Ω → ℝ) (hU : Measurable U) :
        Measurable (fun p : ℝ × Ω => ∫ x, U ((p.1, x), p.2) ∂X) := by
      have harg' : Measurable (fun p : (ℝ × Ω) × Plane => ((p.1.1, p.2), p.1.2)) :=
        (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
      have hm' := hU.comp harg'
      exact (hm'.stronglyMeasurable.integral_prod_right' (ν := X)).measurable
    refine (Measure.ae_ae_comm (μ := T) (ν := P) (measurableSet_eq_fun (hm J hJm) (hm G hGm))).mp ?_
    obtain ⟨_, _, hsmooth⟩ := flowWeak_smoothing_input η hd hv hdl hlt hξ h1 h2 hsr 2
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc r t) measurableSet_Icc] with q hq
    have hsq := hsr.le.trans hq.1
    obtain ⟨_, _, _, hs⟩ := hsmooth q hq.1
    have hper := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s q hsq).2.2.1
    filter_upwards [hs, hper] with ω hs hp'
    have hH : ContDiff ℝ 2 (H q ω) := ((hs h hp).2.2.1).of_le (by simp)
    have hφq : ContDiff ℝ 2 (fun x => φ (q, x)) :=
      (hφ.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
    let u : Plane → ℝ := H q ω
    have hsplit (x : Plane) : J ((q, x), ω) =
        (D (q, x) * u x + φ (q, x) * c q x ω) + φ (q, x) * Δ u x / 2 := by
      simp only [J, F, b, c, Hc, max_eq_left hsq, flowWeak_drift_eq hH, u]
      ring
    have hsplit' (x : Plane) : G ((q, x), ω) =
        (D (q, x) * u x + φ (q, x) * c q x ω) + u x * Δ (fun y => φ (q, y)) x / 2 := by
      simp only [G, Hc, max_eq_left hsq, L, u]
      ring
    have hcq : Continuous (fun x => c q x ω) := by
      simp only [c, Hc, max_eq_left hsq]
      exact ((((hH.continuous_fderiv (by norm_num)).norm).pow 2).sub continuous_const).div_const 2
    have hqarg : Continuous (fun x : Plane => (q, x)) := continuous_const.prodMk continuous_id
    have hi : Integrable (fun x => D (q, x) * u x + φ (q, x) * c q x ω) X :=
      KPZ.Foundations.FlowProof.integrable_cell hl hlt (((hDm.comp hqarg).mul
        (H q ω).continuous).add ((hφ.continuous.comp hqarg).mul hcq))
    have hj : Integrable (fun x => φ (q, x) * Δ u x / 2) X :=
      KPZ.Foundations.FlowProof.integrable_cell hl hlt (((hφ.continuous.comp hqarg).mul
        (continuous_lap hH)).div_const 2)
    have hk : Integrable (fun x => u x * Δ (fun y => φ (q, y)) x / 2) X :=
      KPZ.Foundations.FlowProof.integrable_cell hl hlt (((H q ω).continuous.mul (continuous_lap
        hφq)).div_const 2)
    have hleft := integral_add hi hj
    have hright := integral_add hi hk
    simp_rw [hsplit, hsplit']
    rw [hleft, hright, integral_div, integral_div]
    exact congrArg (fun z : ℝ => (∫ x, D (q, x) * u x + φ (q, x) * c q x ω ∂X) + z / 2)
      (flowWeak_periodic_laplacian hl hlt (hφp q) (hp' h hp).1 hφq hH)
  filter_upwards [flowWeak_slab_integrable η hd hv hdl hlt hξ h1 h2 hsr hrt hp,
    hn, hpoint, htransfer] with ω hI hN hpt htr
  obtain ⟨hHi, hbi, hci⟩ := hI
  obtain ⟨hnt, hni, hng⟩ := hN
  have htime : ∀ᵐ p ∂T.prod X, p.1 ∈ Icc r t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hDi := slab_mul hl hlt hDm hHi
  have hbi' := slab_mul hl hlt hφ.continuous hbi
  have hFi : Integrable (fun p => F (p, ω)) (T.prod X) := by
    refine ((hDi.sub hni).add hbi').congr ?_
    filter_upwards [htime] with p hp'
    simp only [F, Hc, b, H, n, Pi.add_apply, Pi.sub_apply, max_eq_left (hsr.le.trans hp'.1)]
    ring
  have hJi : Integrable (fun p => J (p, ω)) (T.prod X) := hFi.add hni
  have hGi : Integrable (fun p => G (p, ω)) (T.prod X) := by
    have hci' := (hci.sub (integrable_const w)).div_const 2
    refine ((slab_mul hl hlt (hDm.add (hLm.div_const 2)) hHi).add
      (slab_mul hl hlt hφ.continuous hci')).congr ?_
    filter_upwards [htime] with p hp'
    simp only [G, Hc, H, c, max_eq_left (hsr.le.trans hp'.1), Pi.sub_apply, Pi.add_apply]
  have het (q : ℝ) : Integrable (fun x => φ (q, x) * H q ω x) X :=
    KPZ.Foundations.FlowProof.integrable_cell hl hlt ((hφ.continuous.comp
      (continuous_const.prodMk continuous_id)).mul
      (H q ω).continuous)
  have hex := integral_congr_ae hpt
  simp only [rhs, e, en, etime, n, Hc, max_eq_left hsr.le, max_eq_left (hsr.le.trans hrt)] at hex
  have hsum := integral_add ((het r).add hnt) hFi.integral_prod_right
  simp only [Pi.add_apply] at hsum
  rw [hsum, integral_add (het r) hnt, ← integral_prod_symm _ hFi] at hex
  have hcomm : (∫ p, J (p, ω) ∂T.prod X) = ∫ p, G (p, ω) ∂T.prod X := by
    rw [integral_prod _ hJi, integral_prod _ hGi]
    exact integral_congr_ae htr
  have hsum' := integral_add hFi hni
  change (∫ p, J (p, ω) ∂T.prod X) = _ at hsum'
  rw [hsum'] at hcomm
  have hGtime : (∫ p, G (p, ω) ∂T.prod X) =
      ∫ q in r..t, ∫ x in cell l,
        (D (q, x) + L (q, x) / 2) * H q ω x +
          φ (q, x) * (‖fderiv ℝ (H q ω) x‖ ^ 2 - w) / 2 := by
    rw [integral_prod _ hGi, intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc r t) measurableSet_Icc] with q hq
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [G, c, Hc, max_eq_left (hsr.le.trans hq.1)]
      ring
  rw [intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc,
    ← integral_prod _ hni] at hng
  change (∫ x, φ (t, x) * H t ω x ∂X) =
    (∫ x, φ (r, x) * H r ω x ∂X) + ξ g ω + _
  rw [← hGtime]
  linarith only [hex, hng, hcomm]

end KPZ.Foundations
