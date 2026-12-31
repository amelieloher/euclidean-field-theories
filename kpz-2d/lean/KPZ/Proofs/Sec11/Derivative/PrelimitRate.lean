module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Proofs.Sec11.Derivative.Limit
public import KPZ.Proofs.Sec11.Derivative.SliceConvergence
import KPZ.Proofs.Sec11.Derivative.HeightReadout
import KPZ.Proofs.Sec11.Derivative.RemovedReadout
import KPZ.Proofs.Sec11.Derivative.UnitsIntegral
public import KPZ.Proofs.Sec11.Derivative.StartMass
import KPZ.Proofs.Sanity

/-! # The rescaled prelimit rate and the normalized removed mass -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- The prelimit loss as a continuous spatial function of the three slices. -/
@[expose] public noncomputable def spatialRate (y : Plane) (K : KernelSlice) (hs ht : Height) :
    Height :=
  ContinuousMap.const Plane (ht y) - hs -
    K.comp ⟨fun x => (x, y), continuous_id.prodMk continuous_const⟩

private theorem continuous_spatialRate (y : Plane) :
    Continuous (fun p : KernelSlice × Height × Height => spatialRate y p.1 p.2.1 p.2.2) := by
  unfold spatialRate
  exact (((ContinuousMap.continuous_const' (X := Plane)).comp
    ((continuous_eval_const y).comp (continuous_snd.comp continuous_snd))).sub
      (continuous_fst.comp continuous_snd)).sub
        ((ContinuousMap.continuous_precomp _).comp continuous_fst)

/-- Joint convergence of three slices gives local uniform convergence in law of the rate. -/
public theorem tendsto_spatialRate {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S) (d : DerivativeDisk) :
    TendstoInDistribution
      (fun n ω => spatialRate d.endpoint ((S n).toKernelScale.continuousSlice η d.times ω)
        ((S n).heightSlice d.times.1.1 ω) ((S n).heightSlice d.times.1.2 ω)) atTop
      (fun ω => spatialRate d.endpoint (kernelSlice (Z ω).1 d.times)
        (limitHeightSlice (Z ω).2 d.times.1.1) (limitHeightSlice (Z ω).2 d.times.1.2))
      (fun n => (S n).P) P := by
  let f (p : (Fin 1 → KernelSlice) × (Fin 2 → Height)) :=
    spatialRate d.endpoint (p.1 0) (p.2 0) (p.2 1)
  have he (j : Fin 2) : Continuous fun p : (Fin 1 → KernelSlice) × (Fin 2 → Height) =>
      p.2 j := (continuous_apply j).comp continuous_snd
  have hf : Continuous f := (continuous_spatialRate d.endpoint).comp
    (((continuous_apply (0 : Fin 1)).comp continuous_fst).prodMk ((he 0).prodMk (he 1)))
  exact (hS.2.2 1 2 (fun _ => d.times) ![d.times.1.1, d.times.1.2]).continuous_comp hf

/-- The centered initial mass, in the physical units of one observation. -/
@[expose] public noncomputable def diskInitialMass {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (d : DerivativeDisk) (I : Set ℝ)
    (G : Path → ℝ≥0∞) (ω : S.Ω) : ℝ≥0∞ :=
  initialMass η S.d S.v S.ξ I (S.T * d.times.1.1) (S.T * d.times.1.2 + 1)
    (S.radius η • d.endpoint) (fun ω' => center S.side (S.H (S.T * d.times.1.1) ω')) G ω

/-- The exponent before normalization is the full log mass minus the
shifted rate in the fluctuation units. -/
public theorem ae_normalized_exponent {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (d : DerivativeDisk)
    (hg : 2 ≤ S.T * (d.times.1.2 - d.times.1.1)) :
    let s := S.T * d.times.1.1
    let t := S.T * d.times.1.2
    let f (ω : S.Ω) := spatialRate d.endpoint (guardedTranslatedSlice S.toKernelScale η d.times 1 ω)
      (S.heightSlice d.times.1.1 ω) (S.heightSlice d.times.1.2 ω)
    ∀ᵐ ω ∂S.P, ∀ x : Plane,
      freeHeight η S.d S.v S.ξ (s + 1) (t + 1) (S.radius η • x) (S.radius η • d.endpoint) ω +
        smoothedHeight 1 (center S.side (S.H s ω)) (S.radius η • x) =
      smoothedHeight 1 (S.H t ω) (S.radius η • d.endpoint) - cellMean S.side (S.H s ω) -
        S.size η S.T * f ω x := by
  let s := S.T * d.times.1.1
  let t := S.T * d.times.1.2
  let A := S.size η S.T
  have hA : 0 < A := zero_lt_one.trans_le
    (one_le_twoEndedGrowthSize η S.v S.Pp S.d S.ξp S.T)
  have hl : 0 < S.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge
  filter_upwards [LimitHeights.periodic_ae S s, KPZ.stationaryScale_heightSlice_apply_ae S
    d.times.1.1,
    KPZ.stationaryScale_heightSlice_apply_ae S d.times.1.2] with ω hper hs ht x
  simp only [spatialRate, ContinuousMap.sub_apply, ContinuousMap.const_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [guardedTranslatedSlice_of_guard _ _ _ _ hg]
  change _ = _ - A * (S.heightSlice d.times.1.2 ω d.endpoint -
    S.heightSlice d.times.1.1 ω x - ((_ - _) / A))
  rw [ht, hs, smoothedHeight_center hl S.side_lt hper _ one_pos]
  rw [show S.toKernelScale.size η S.T = A from rfl, mul_sub]
  dsimp only [s, t]
  field_simp
  ring

/-- The numerator after removing the initial two units, divided by the full mass,
is the Laplace integral of the negative shifted rate. -/
public theorem ae_removed_laplace {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (d : DerivativeDisk) (hT : 0 < S.T)
    (hg : 2 ≤ S.T * (d.times.1.2 - d.times.1.1)) (g : Plane → ℝ≥0∞) (hmg : Measurable g) :
    let s := S.T * d.times.1.1
    let t := S.T * d.times.1.2
    let f (ω : S.Ω) := spatialRate d.endpoint (guardedTranslatedSlice S.toKernelScale η d.times 1 ω)
      (S.heightSlice d.times.1.1 ω) (S.heightSlice d.times.1.2 ω)
    ∀ᵐ ω ∂S.P, diskInitialMass S d (Icc s t \ Icc s (s + 2)) (fun X => g (X (s + 1))) ω /
        diskInitialMass S d (Icc s t) 1 ω =
      ENNReal.ofReal (S.radius η ^ 2) *
        ∫⁻ x, g (S.radius η • x) * ENNReal.ofReal (Real.exp (-(S.size η S.T * f ω x))) := by
  let s := S.T * d.times.1.1
  let t := S.T * d.times.1.2
  let R := S.radius η
  let A := S.size η S.T
  let y := R • d.endpoint
  have hst : s + 2 ≤ t := by dsimp [s, t]; rw [mul_sub] at hg; linarith
  have hA : 0 < A := zero_lt_one.trans_le
    (one_le_twoEndedGrowthSize η S.v S.Pp S.d S.ξp S.T)
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hT hA)
  have hn := ae_centered_initialMass_one S (show s < t by linarith) y
  have hr := ae_removed_initialMass_readout S (b := s) le_rfl hst y g hmg
  filter_upwards [hn, hr, ae_normalized_exponent S d hg] with ω hn hr ho
  let B := smoothedHeight 1 (S.H t ω) y - cellMean S.side (S.H s ω)
  let f := spatialRate d.endpoint (guardedTranslatedSlice S.toKernelScale η d.times 1 ω)
    (S.heightSlice d.times.1.1 ω) (S.heightSlice d.times.1.2 ω)
  let F (z : Plane) := freeHeight η S.d S.v S.ξ (s + 1) (t + 1) z y ω +
    smoothedHeight 1 (center S.side (S.H s ω)) z
  change _ / _ = ENNReal.ofReal (R ^ 2) *
    ∫⁻ x, g (R • x) * ENNReal.ofReal (Real.exp (-(A * f x)))
  have he (x : Plane) : F (R • x) = B - A * f x := ho x
  have hsF : Continuous F := by
    have hcont : Continuous fun z : Plane => F (R • z) := by
      simp only [he]
      exact continuous_const.sub (continuous_const.mul f.continuous)
    have hc : Continuous fun z : Plane => F (R • (R⁻¹ • z)) := hcont.comp (show Continuous (fun z : Plane => R⁻¹ • z) by fun_prop)
    simpa only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using hc
  change diskInitialMass S d (Icc s t \ Icc s (s + 2)) (fun X => g (X (s + 1))) ω /
    diskInitialMass S d (Icc s t) 1 ω = _
  unfold diskInitialMass
  rw [show s + 1 - s = 1 by ring] at hr
  rw [initialMass_cut_eq S (s := s) (t := t) le_rfl y _ ω, hn]
  rw [hr]
  change (∫⁻ z, g z * ENNReal.ofReal (Real.exp (F z))) / ENNReal.ofReal (Real.exp B) = _
  have hmf : Measurable (fun z => g z * ENNReal.ofReal (Real.exp (F z))) :=
    hmg.mul hsF.measurable.exp.ennreal_ofReal
  rw [plane_lintegral_rescale hR hmf]
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← lintegral_mul_const' _ _ (by simp [ENNReal.inv_eq_top, Real.exp_pos B])]
  refine lintegral_congr fun x => ?_
  rw [mul_assoc, he]
  change g (R • x) * (ENNReal.ofReal (Real.exp (B - A * f x)) / ENNReal.ofReal (Real.exp B)) = _
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos B), ← Real.exp_sub]
  rw [show B - A * f x - B = -(A * f x) by ring]

end KPZ.DerivativeProof
