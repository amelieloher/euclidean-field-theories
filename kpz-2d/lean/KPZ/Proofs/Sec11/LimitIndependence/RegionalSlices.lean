module

public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Regional versions of the slices in the independence argument in
Step 4 of the proof of Theorem 11.1. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

/-- An evaluation of a guarded kernel slice has a version using only the noise of its active slab. -/
theorem fixedTimes_regional_kernelSlice (η : Mollifier) {Cw : ℝ} (B : KernelScale Cw)
    (st : OrderedTimes) (ht : 2 ≤ B.T * (st.1.2 - st.1.1)) (z : Plane × Plane) :
    ∃ G : B.Ω → ℝ,
      Measurable[noiseSigma B.ξ (Icc (B.T * st.1.1 + 1) (B.T * st.1.2 - 1) ×ˢ univ)] G ∧
      (fun ω => B.continuousSlice η st ω z) =ᵐ[B.P] G := by
  let s := B.T * st.1.1
  let t := B.T * st.1.2
  let I := Icc (s + 1) (t - 1)
  have hst : s + 2 ≤ t := by dsimp [s, t]; rw [mul_sub] at ht; linarith
  have hd : ENNReal.ofReal B.d ≤ B.side :=
    (ENNReal.ofReal_le_ofReal B.window.d_le_one).trans
      (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ B.side from
        (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans B.side_ge))
  obtain ⟨g, hgm, hge⟩ := locality η B.d B.v B.side B.window.d_pos B.window.v_pos.le
    hd B.Ω B.P B.ξ B.white I measurableSet_Icc s t (by linarith)
    (fun _ => univ) (fun _ => isClosed_univ)
  have hloc : noiseSigma B.ξ
      {p : ℝ × Plane | p.1 ∈ I ∩ Icc s t ∧ ∃ b ∈ (univ : Set Plane),
        torusNorm B.side (p.2 - b) ≤ B.d / 8} ≤ noiseSigma B.ξ (I ×ˢ univ) :=
    Regional.noiseSigma_mono
    (fun _ hp => ⟨hp.1.1, mem_univ _⟩)
  have hexp := (twoEndedConvex η B.d B.v B.side B.window.d_pos B.window.v_pos.le
    hd B.Ω B.P B.ξ B.white.toIsWhiteNoise s t hst).1
  let p := (B.radius η • z.1, B.radius η • z.2)
  let ν : Kernel B.Ω (Plane × Plane) := Kernel.const B.Ω (Measure.dirac p)
  have hg : Measurable[noiseSigma B.ξ (I ×ˢ univ)] (fun ω => g (p, ω)) :=
    (hgm.comp (measurable_const.prodMk measurable_id)).mono hloc le_rfl
  have he : twoEndedMass η B.d B.v B.ξ s t p.1 p.2 =ᵐ[B.P] fun ω => g (p, ω) := by
    filter_upwards [hge ν inferInstance] with ω hω
    simpa only [tubeMass, twoEndedMass, mass, ν, Kernel.const_apply,
      lintegral_dirac, mem_univ, implies_true, ofPred_true, indicator_univ] using hω
  refine ⟨fun ω => ((Real.log (g (p, ω)).toReal + Real.log (heatKernel (t - s) (p.2 - p.1))) -
    velocity η B.d B.v B.Pp B.ξp * (B.T * (st.1.2 - st.1.1))) / B.size η B.T,
    (((Real.measurable_log.comp hg.ennreal_toReal).add measurable_const).sub
      measurable_const).div_const _, ?_⟩
  filter_upwards [hexp, he] with ω hω hEq
  change B.continuousSlice η st ω (z.1, z.2) = _
  rw [fixedTimes_continuousSlice_apply B st ht]
  have hl : Real.log (g (p, ω)).toReal = twoEndedHeight η B.d B.v B.ξ s t p.1 p.2 ω := by
    rw [← hEq, hω p.1 p.2, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  change ((twoEndedHeight η B.d B.v B.ξ s t p.1 p.2 ω +
    Real.log (heatKernel (t - s) (p.2 - p.1))) - _) / B.size η B.T = _
  rw [hl]

/-- A spatial height difference has a version measurable in the past noise. -/
theorem fixedTimes_regional_heightShape {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (s : ℝ) (x : Plane) :
    ∃ G : S.Ω → ℝ, Measurable[noiseSigma S.ξ (Iic (S.T * s) ×ˢ univ)] G ∧
      (fun ω => S.heightSlice s ω x - S.heightSlice s ω 0) =ᵐ[S.P] G := by
  let u := S.T * s
  obtain ⟨φ, hφ, hEq⟩ := S.stationary.past u
  obtain ⟨k, hk⟩ := exists_nat_gt (-u)
  have hper : ∀ᵐ ω ∂S.P, IsPeriodic S.side (S.H u ω) :=
    (S.stationary.solves k).periodic.mono fun ω hω => hω u (by linarith)
  have hside : 0 < S.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge
  have hm (x : Plane) : Measurable[noiseSigma S.ξ (Iic u ×ˢ univ)]
      (fun ω => smoothedHeight 1 (φ ω) x) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk hφ).prodMk measurable_const)
  refine ⟨fun ω => (smoothedHeight 1 (φ ω) (S.toKernelScale.radius η • x) -
    smoothedHeight 1 (φ ω) 0) / S.toKernelScale.size η S.T,
    ((hm _).sub (hm _)).div_const _, ?_⟩
  filter_upwards [hper, hEq] with ω hp he
  have hcont : Continuous (smoothedHeight 1 (S.H u ω)) :=
    (smoothedHeightCalculus (S.H u ω) (KPZ.Foundations.Tools.bounded_of_periodic hside S.side_lt
      (h := _) hp)
      1 zero_lt_one).2.1.continuous
  have hc (y : Plane) : smoothedHeight 1 (center S.side (S.H u ω)) y =
      smoothedHeight 1 (S.H u ω) y - cellMean S.side (S.H u ω) := by
    have hcenter : center S.side (S.H u ω) =
        S.H u ω + ContinuousMap.const Plane (-cellMean S.side (S.H u ω)) := by
      ext z
      exact sub_eq_add_neg _ _
    rw [hcenter, sub_eq_add_neg]
    exact StationaryShift.smooth_add hside S.side_lt zero_lt_one hp _ y
  let r := S.toKernelScale.radius η
  let a := S.toKernelScale.size η S.T
  let b := smoothedHeight 1 (S.H 0 ω) 0 +
    velocity η S.d S.v S.Pp S.ξp * (S.T * s)
  let f (z : Plane) := (smoothedHeight 1 (S.H u ω) (r • z) - b) / a
  have hf : Continuous f :=
    ((hcont.comp (continuous_id.const_smul r)).sub continuous_const).div_const a
  have hslice : ⇑(S.heightSlice s ω) = f := by
    unfold StationaryScale.heightSlice
    have hfun : (fun z : Plane =>
      (smoothedHeight 1 (S.H (S.T * s) ω) (r • z) - smoothedHeight 1 (S.H 0 ω) 0 -
        velocity η S.d S.v S.Pp S.ξp * (S.T * s)) / a) = f := by
      funext z
      dsimp only [f, b, u]
      rw [sub_sub]
    rw [hfun]
    exact toHeight_of_continuous hf
  change S.heightSlice s ω x - S.heightSlice s ω 0 =
    (smoothedHeight 1 (φ ω) (r • x) - smoothedHeight 1 (φ ω) 0) / a
  rw [hslice, ← he, hc, hc]
  simp only [f, smul_zero, ← sub_div, sub_sub_sub_cancel_right]

end KPZ.Foundations
