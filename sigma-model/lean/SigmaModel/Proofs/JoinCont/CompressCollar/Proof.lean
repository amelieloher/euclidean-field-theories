module

public import SigmaModel.Statements.JoinCont.Collar
import SigmaModel.Statements.JoinCont.PathAssembly
import SigmaModel.Proofs.JoinCont.Port.One.Exterior
import SigmaModel.Proofs.JoinCont.CompressCollar.Field
import SigmaModel.Proofs.JoinCont.CompressCollar.Estimate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # `JoinContCompressCollar`
referee C2, P2:L4207–4219. The field is composed with the radial compression of
`JoinContRadialMap`; its energy on the band is read in logarithmic polar coordinates
(`JoinContPolarEnergy`). The smoothing width is chosen after the field, so that the two
corners of the ramp cost at most `s B`. The constant is `4000`.
-/

public section

open MeasureTheory Set Filter Topology

namespace SigmaModel

namespace JoinContCompressCollar

private theorem joinPolar_eq (u θ : ℝ) : joinPolar u θ = Real.exp u •
    (Real.cos θ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  unfold joinPolar
  congr 1
  ext i
  fin_cases i <;> simp

private theorem hasDerivAt_radius (u θ : ℝ) :
    HasDerivAt (fun t => joinPolar t θ) (joinPolar u θ) u := by
  simp only [joinPolar_eq]
  exact (Real.hasDerivAt_exp u).smul_const _

private theorem hasDerivAt_angle (u θ : ℝ) :
    HasDerivAt (fun t => joinPolar u t) (joinPolar u (θ + Real.pi / 2)) θ := by
  simp only [joinPolar_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_smul]
  have h := (((Real.hasDerivAt_cos θ).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add ((Real.hasDerivAt_sin θ).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).const_smul (Real.exp u)
  rw [neg_smul] at h
  exact h

private theorem continuous_joinPolar : Continuous fun p : ℝ × ℝ => joinPolar p.1 p.2 := by
  simp only [joinPolar_eq]
  fun_prop

/-- The radial derivative of `v` in logarithmic polar coordinates, by the chain rule. -/
private noncomputable def radialAt (v : JoinContField) (u θ : ℝ) : Amb 3 :=
  fderiv ℝ v (joinPolar u θ) (joinPolar u θ)

private noncomputable def angularAt (v : JoinContField) (u θ : ℝ) : Amb 3 :=
  fderiv ℝ v (joinPolar u θ) (joinPolar u (θ + Real.pi / 2))

/-- Radial energy of the circle of logarithmic radius `ρ + y`, frozen above `ρ + a`. -/
private noncomputable def radialEnergy (v : JoinContField) (ρ a y : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖radialAt v (min (ρ + y) (ρ + a)) θ‖ ^ 2

private noncomputable def angularEnergy (v : JoinContField) (ρ a y : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖angularAt v (min (ρ + y) (ρ + a)) θ‖ ^ 2

variable {R ρ a s : ℝ} {v : JoinContField}

private theorem polar_mem (hR : Real.exp (ρ + a) < R) {u : ℝ} (hu : u ≤ ρ + a) (θ : ℝ) :
    joinPolar u θ ∈ joinContRegion R := by
  rw [joinContRegion, Metric.mem_ball, dist_zero_right, norm_polar]
  linarith [Real.exp_le_exp.2 hu]

private theorem continuous_traces (hv : JoinContRegular R v) (hR : Real.exp (ρ + a) < R) :
    Continuous (radialEnergy v ρ a) ∧ Continuous (angularEnergy v ρ a) := by
  have dv : ContinuousOn (fderiv ℝ v) (joinContRegion R) :=
    hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have cu : Continuous fun p : ℝ × ℝ => min (ρ + p.1) (ρ + a) :=
    (continuous_const.add continuous_fst).min continuous_const
  have cP : Continuous fun p : ℝ × ℝ => joinPolar (min (ρ + p.1) (ρ + a)) p.2 :=
    continuous_joinPolar.comp (cu.prodMk continuous_snd)
  have cQ : Continuous fun p : ℝ × ℝ =>
      joinPolar (min (ρ + p.1) (ρ + a)) (p.2 + Real.pi / 2) :=
    continuous_joinPolar.comp (cu.prodMk (continuous_snd.add continuous_const))
  have cd := dv.comp_continuous cP fun p => polar_mem hR (min_le_right _ _) p.2
  exact ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((cd.clm_apply cP).norm.pow 2) _ _,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((cd.clm_apply cQ).norm.pow 2) _ _⟩

/-- The energy on the band of the field composed with a ramp. -/
private theorem band_energy (hP : JoinContPolarEnergy.Stmt) (hs : 0 < s)
    (hR : Real.exp (ρ + 4 * s) < R) (hv : JoinContRegular R v) {f : ℝ → ℝ} (hf : Ramp s f) :
    joinContEnergy (fun x => v (move ρ s f x)) (joinContBand ρ s) =
      (∫ y in (-(4 * s))..(4 * s), (deriv f y ^ 2 * radialEnergy v ρ (4 * s) (f y) +
        angularEnergy v ρ (4 * s) (f y))) / 2 := by
  set q : JoinContField := fun x => v (move ρ s f x) with hq
  have qreg : JoinContRegular R q := regular_comp hs hf hR hv
  have h := hP R (ρ - 4 * s) (ρ + 4 * s) (by linarith) hR.le q qreg
  rw [joinContBand, h]
  congr 1
  have shift := intervalIntegral.integral_comp_sub_right
    (a := ρ - 4 * s) (b := ρ + 4 * s)
    (fun y => deriv f y ^ 2 * radialEnergy v ρ (4 * s) (f y) +
      angularEnergy v ρ (4 * s) (f y)) ρ
  rw [show ρ - 4 * s - ρ = -(4 * s) by ring, add_sub_cancel_left] at shift
  rw [← shift]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by linarith)] at hu
  have hy : u - ρ ∈ Icc (-(4 * s)) (4 * s) :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have top : ρ + f (u - ρ) ≤ ρ + 4 * s := by linarith [(hf.mem_Icc hs hy).2]
  have val : ∀ t θ : ℝ, q (joinPolar t θ) = v (joinPolar (ρ + f (t - ρ)) θ) := fun t θ => by
    simp only [hq, move_polar hs hf]
  have dv : ∀ θ, HasFDerivAt v (fderiv ℝ v (joinPolar (ρ + f (u - ρ)) θ))
      (joinPolar (ρ + f (u - ρ)) θ) := fun θ =>
    ((hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds (polar_mem hR top θ))).differentiableAt
      (by norm_num)).hasFDerivAt
  have ang : ∀ θ, joinAngularDeriv q u θ = angularAt v (ρ + f (u - ρ)) θ := fun θ => by
    unfold joinAngularDeriv
    simp only [val]
    exact ((dv θ).comp_hasDerivAt θ (hasDerivAt_angle _ θ)).deriv
  have rad : ∀ θ, joinRadialDeriv q u θ =
      deriv f (u - ρ) • radialAt v (ρ + f (u - ρ)) θ := fun θ => by
    unfold joinRadialDeriv
    simp only [val]
    have inner : HasDerivAt (fun t => ρ + f (t - ρ)) (deriv f (u - ρ)) u :=
      (((hf.smooth.differentiable (by norm_num)) _).hasDerivAt.comp_sub_const u ρ).const_add ρ
    have out : HasDerivAt (fun t => v (joinPolar t θ)) (radialAt v (ρ + f (u - ρ)) θ)
        (ρ + f (u - ρ)) := HasFDerivAt.comp_hasDerivAt (f := fun t => joinPolar t θ)
      (ρ + f (u - ρ)) (dv θ) (hasDerivAt_radius _ θ)
    exact (out.scomp u inner).deriv
  have dc : ContinuousOn (fderiv ℝ v) (joinContRegion R) :=
    hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have cP : Continuous fun θ => joinPolar (ρ + f (u - ρ)) θ :=
    continuous_joinPolar.comp (continuous_const.prodMk continuous_id)
  have cQ : Continuous fun θ => joinPolar (ρ + f (u - ρ)) (θ + Real.pi / 2) :=
    continuous_joinPolar.comp (continuous_const.prodMk (continuous_id.add continuous_const))
  have cd := dc.comp_continuous cP fun θ => polar_mem hR top θ
  have i1 : IntervalIntegrable (fun θ => ‖radialAt v (ρ + f (u - ρ)) θ‖ ^ 2) volume 0
      (2 * Real.pi) := ((cd.clm_apply cP).norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => ‖angularAt v (ρ + f (u - ρ)) θ‖ ^ 2) volume 0
      (2 * Real.pi) := ((cd.clm_apply cQ).norm.pow 2).intervalIntegrable _ _
  simp only [rad, ang, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [intervalIntegral.integral_add (i1.const_mul _) i2, intervalIntegral.integral_const_mul,
    radialEnergy, angularEnergy, min_eq_left top]

end JoinContCompressCollar

open JoinContCompressCollar JoinContAnnulusTransfer in
/-- Compression of the collar, from the radial map and the polar energy identity. -/
theorem JoinContCompressCollar.proof_of (hM : JoinContRadialMap.Stmt)
    (hP : JoinContPolarEnergy.Stmt) : JoinContCompressCollar.Stmt := by
  refine ⟨4000, by norm_num, fun R ρ s B hs _ hB hR v hv htr hbd => ?_⟩
  obtain ⟨cA, cG⟩ := continuous_traces hv hR
  set A := radialEnergy v ρ (4 * s) with hA
  set G := angularEnergy v ρ (4 * s) with hG
  have A0 : ∀ y, 0 ≤ A y := fun y =>
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity
  have G0 : ∀ y, 0 ≤ G y := fun y =>
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity
  obtain ⟨M, hMb⟩ := (isCompact_Icc (a := -(4 * s)) (b := 4 * s)).exists_bound_of_continuousOn
    cG.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hMb 0 ⟨by linarith, by linarith⟩)
  have sB : 0 < s * B := mul_pos hs (by linarith)
  set δ := min (s / 4) (s * B / (4 * (M + 1))) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have corner : 4 * δ * M ≤ s * B := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))).1
      (min_le_right (s / 4) (s * B / (4 * (M + 1))))
    rw [← hδdef] at h
    linarith [show δ * (4 * (M + 1)) = 4 * δ * M + 4 * δ by ring]
  obtain ⟨φ, φ0, φ1, hφ, hdc, hsp⟩ := hM s δ hs hδ (min_le_left _ _)
  have fam : Family s φ := ⟨fun t ht => ⟨(hφ t ht).1.of_le (WithTop.coe_le_coe.2 le_top),
    (hφ t ht).2.1, (hφ t ht).2.2.1⟩, hdc, hsp⟩
  -- the energy of the given field on the band
  have base := band_energy hP hs hR hv (Ramp.id (s := s))
  have eid : (fun x => v (move ρ s (fun u => u) x)) = v := by
    funext x
    simp [move, scale]
  rw [eid] at base
  simp only [deriv_id'', one_pow, one_mul, ← hA, ← hG] at base
  have iA : IntervalIntegrable A volume (-(4 * s)) (4 * s) := cA.intervalIntegrable _ _
  have iG : IntervalIntegrable G volume (-(4 * s)) (4 * s) := cG.intervalIntegrable _ _
  rw [intervalIntegral.integral_add iA iG] at base
  have trace : G 0 ≤ 256 * B := by
    refine le_trans (le_of_eq ?_) htr
    simp only [hG, angularEnergy, joinTraceEnergy, add_zero,
      min_eq_left (show ρ ≤ ρ + 4 * s by linarith)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h := ((hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds
      (polar_mem hR (show ρ ≤ ρ + 4 * s by linarith) θ))).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_angle ρ θ)
    simp only [joinAngularDeriv, angularAt]
    exact congrArg (fun z => ‖z‖ ^ 2) h.deriv.symm
  -- the energy cap along the compression
  have cap : ∀ t ∈ Icc (0 : ℝ) 1,
      joinContEnergy (fun x => v (move ρ s (φ t) x)) (joinContDisk R) ≤
        joinContEnergy v (joinContDisk R) + 4000 * s * B := by
    intro t ht
    have hf := fam.ramp t ht
    obtain ⟨d, hd, h0, h1⟩ := (hφ t ht).2.2.2
    have sub : joinContBand ρ s ⊆ joinContDisk R := fun x hx => by
      simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right]
      linarith [hx.2]
    have split := joinCont_energy_split hv (regular_comp hs hf hR hv)
      (S := joinContBand ρ s) (isOpen_annulus _ _).measurableSet
      (volume_frontier_annulus _ _)
      (fun x hx => by simp only [move_outside hs hf hx])
      (T := joinContDisk R) Metric.isClosed_closedBall.measurableSet
      (Metric.closedBall_subset_closedBall (by linarith) : joinContDisk R ⊆ joinContDisk (R + 1))
    rw [inter_eq_right.2 sub] at split
    have new := band_energy hP hs hR hv hf
    rw [← hA, ← hG] at new
    have fc : Continuous (φ t) := hf.smooth.continuous
    have dc : Continuous (deriv (φ t)) := hf.smooth.continuous_deriv (by norm_num)
    have j1 : IntervalIntegrable (fun y => deriv (φ t) y ^ 2 * A (φ t y)) volume
        (-(4 * s)) (4 * s) := ((dc.pow 2).mul (cA.comp fc)).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun y => G (φ t y)) volume (-(4 * s)) (4 * s) :=
      (cG.comp fc).intervalIntegrable _ _
    rw [intervalIntegral.integral_add j1 j2] at new
    have hl : φ t (-(4 * s)) = -(4 * s) :=
      hf.fixes _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have hr : φ t (4 * s) = 4 * s := hf.fixes _ (by rw [abs_of_pos (by linarith)]; linarith)
    have rad := radial_le (by linarith : -(4 * s) ≤ 4 * s) hf.smooth hf.slope hl hr cA A0
    have ang := angular_le hs hδ hf.smooth (fun u => (hf.slope u).1) hd h0 h1
      (fun y hy => hf.mem_Icc hs hy) hl hr cG G0 M0
      (fun y hy => (le_abs_self _).trans (hMb y hy))
    have h4 : 4 * s * G 0 ≤ 4 * s * (256 * B) := mul_le_mul_of_nonneg_left trace (by linarith)
    have old := joinCont_energy_nonneg v (joinContBand ρ s)
    have nA : 0 ≤ ∫ y in (-(4 * s))..(4 * s), A y :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ => A0 y
    have nG : 0 ≤ ∫ y in (-(4 * s))..(4 * s), G y :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ => G0 y
    linarith
  refine ⟨_, _, homotopy fam hs hR hv φ0 cap, fun u hu θ => ?_⟩
  have h1 : φ 1 (u - ρ) = 0 := φ1 _ (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  simp only [move_polar hs (fam.ramp 1 (by simp)), h1, add_zero]

end SigmaModel
