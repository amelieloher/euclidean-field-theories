module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
public import KPZ.Statements.Foundations.Noise
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Bary
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Lower
import KPZ.Proofs.SHF.LimitProps.Slab
import KPZ.Proofs.SHF.Fluctuations.DiskMass.LowerLp
import KPZ.Proofs.Common.GaussianKernels

/-!
# Step 5 of the proof of Lemma 6.2 of the SHF paper: the barycentre is a function of the noise
during `[0, 1/2]`

Source: `paper-shf/sections/06-fluctuations.tex:139` ("For a random point `x̄` that is a function
of the noise during `[0,1/2]`").

* `bary_apply`: the coordinates of `x̄` are `∬ 𝒰_1(x) 1_{B_1}(z)(z_i + 1) 𝒵_{0,1/2}(dx,dz)/ζ(B_1) - 1`.
* `exists_bary_version`: `x̄` agrees almost surely with a function measurable for the noise in
  `[0,1/2] × ℝ²` (`LimitProps.ae_lintegral_slab` for the three masses).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- `∬ 𝒰_1(x) f(z) 𝒵_{0,1/2}(dx,dz) = ∫ 𝒰_1(x) ∫ Π^{[0,1/2]}_{0,1/2}(x,z) f(z) dz dx`. -/
theorem lintegral_kernelFlow_half (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (ω : Ω)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, unitDisk w.1 * f w.2 ∂(kernelFlow η d v ξ 0 (1 / 2) ω) = ∫⁻ x, unitDisk x *
      ∫⁻ z, transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω * f z := by
  have hg : Measurable fun w : Plane × Plane => unitDisk w.1 * f w.2 :=
    (measurable_unitDisk.comp measurable_fst).mul (hf.comp measurable_snd)
  have hK := measurable_transitionKernel η hξ hd hv
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2))) (by norm_num : (0 : ℝ) < 1 / 2) ω
  have hgK : Measurable fun w : Plane × Plane => unitDisk w.1 * f w.2 *
      transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) w.1 w.2 ω := hg.mul hK
  rw [lintegral_kernelFlow η hξ hd hv (by norm_num) hg ω, Measure.volume_eq_prod,
    lintegral_prod _ hgK.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hKx : Measurable fun z : Plane =>
      transitionKernel η d v ξ (Icc 0 (1 / 2)) 0 (1 / 2) x z ω * f z :=
    (hK.comp (f := fun z : Plane => (x, z)) (measurable_const.prodMk measurable_id)).mul hf
  rw [← lintegral_const_mul _ hKx]
  refine lintegral_congr fun z => ?_
  change unitDisk x * f z * _ = _
  ring

theorem measurable_coord (i : Fin 2) : Measurable fun z : Plane => z i :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).continuous.measurable

theorem ballInd_mul_coord_le (i : Fin 2) (z : Plane) :
    ballInd z * ENNReal.ofReal (z i + 1) ≤ 2 := by
  unfold ballInd
  by_cases hz : z ∈ Metric.closedBall (0 : Plane) 1
  · rw [indicator_of_mem hz, Pi.one_apply, one_mul]
    have h1 := PiLp.norm_apply_le z i
    have h2 := mem_closedBall_zero_iff.1 hz
    rw [Real.norm_eq_abs] at h1
    calc ENNReal.ofReal (z i + 1) ≤ ENNReal.ofReal 2 :=
          ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (z i)])
      _ = 2 := by norm_num
  · simp [indicator_of_notMem hz]

/-- **The coordinates of the barycentre.** -/
theorem bary_apply (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {ω : Ω}
    (h0 : 0 < ballMass η d v ξ ω) (htop : ballMass η d v ξ ω < ⊤) (i : Fin 2) :
    bary η d v ξ ω i = ((∫⁻ w, unitDisk w.1 * (ballInd w.2 * ENNReal.ofReal (w.2 i + 1))
      ∂(kernelFlow η d v ξ 0 (1 / 2) ω)) / ballMass η d v ξ ω).toReal - 1 := by
  have := zetaOne_isProb η hξ hd hv h0 htop
  set μ := zetaOne η d v ξ ω
  have hae : ∀ᵐ z ∂μ, z ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [ae_iff]
    exact zetaOne_compl η ω
  have hint : Integrable (fun z : Plane => z) μ := by
    refine Integrable.of_bound (C := 1) aestronglyMeasurable_id ?_
    filter_upwards [hae] with z hz
    simpa using hz
  have hci : Integrable (fun z : Plane => z i) μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).integrable_comp hint
  have ha : bary η d v ξ ω i = ∫ z, z i ∂μ :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).integral_comp_comm hint).symm
  have hb : ∫ z, z i ∂μ = ∫ z, (z i + 1) ∂μ - 1 := by
    rw [integral_add hci (integrable_const 1), integral_const, probReal_univ, one_smul]
    ring
  have hnn : ∀ᵐ z ∂μ, 0 ≤ z i + 1 := by
    filter_upwards [hae] with z hz
    have h1 := PiLp.norm_apply_le z i
    have h2 := mem_closedBall_zero_iff.1 hz
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le (z i)]
  have hc : ∫ z, (z i + 1) ∂μ = (∫⁻ z, ENNReal.ofReal (z i + 1) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnn ((measurable_coord i).add_const 1).aestronglyMeasurable
  have hf : Measurable fun z : Plane => ENNReal.ofReal (z i + 1) :=
    ENNReal.measurable_ofReal.comp ((measurable_coord i).add_const 1)
  have hd' : ∫⁻ z, ENNReal.ofReal (z i + 1) ∂μ = (ballMass η d v ξ ω)⁻¹ *
      ∫⁻ w, unitDisk w.1 * (ballInd w.2 * ENNReal.ofReal (w.2 i + 1))
        ∂(kernelFlow η d v ξ 0 (1 / 2) ω) := by
    have hbf : Measurable fun z : Plane => ballInd z * ENNReal.ofReal (z i + 1) :=
      measurable_ballInd.mul hf
    rw [lintegral_kernelFlow_half η hξ hd hv ω hbf, show μ = zetaOne η d v ξ ω from rfl, zetaOne,
      lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_zetaDens η hξ hd hv ω) hf]
    congr 1
    exact lintegral_zetaDens η hξ hd hv ω hf
  rw [ha, hb, hc, hd', ENNReal.div_eq_inv_mul]

/-- `∬ 𝒰_1(x) p_{1/2}(z-x) dx dz = 1`. -/
theorem lintegral_unitDisk_heat :
    ∫⁻ w : Plane × Plane, unitDisk w.1 * ENNReal.ofReal (heatKernel (1 / 2 - 0) (w.2 - w.1)) =
      1 := by
  have h1 := (diskLaw_isProb (q := 1) (t := 1 / 2) one_pos (by norm_num)).measure_univ
  rw [diskLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [sub_zero]
  exact h1

/-- **`x̄` is a function of the noise during `[0,1/2]`**, up to a null set. -/
theorem exists_bary_version (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) :
    ∃ X : Ω → Plane, Measurable[noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)] X ∧
      bary η d v ξ =ᵐ[P] X := by
  have hwn := hξ.toIsWhiteNoise
  set F : Fin 2 → Plane × Plane → ℝ≥0∞ := fun i w =>
    unitDisk w.1 * (ballInd w.2 * ENNReal.ofReal (w.2 i + 1)) with hFdef
  have hFm : ∀ i, Measurable (F i) := fun i =>
    (measurable_unitDisk.comp measurable_fst).mul ((measurable_ballInd.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (((measurable_coord i).comp measurable_snd).add_const 1)))
  have hheat : Measurable fun w : Plane × Plane =>
      ENNReal.ofReal (heatKernel (1 / 2 - 0) (w.2 - w.1)) :=
    (measurable_ofReal_heatKernel _).comp (measurable_snd.sub measurable_fst)
  have hFc : ∀ i, ∫⁻ w, F i w * ENNReal.ofReal (heatKernel (1 / 2 - 0) (w.2 - w.1)) ≠ ⊤ := by
    intro i
    refine ne_top_of_le_ne_top (b := 2 * 1) (by norm_num) ?_
    have hUh : Measurable fun w : Plane × Plane =>
        unitDisk w.1 * ENNReal.ofReal (heatKernel (1 / 2 - 0) (w.2 - w.1)) :=
      (measurable_unitDisk.comp measurable_fst).mul hheat
    rw [← lintegral_unitDisk_heat, ← lintegral_const_mul _ hUh]
    refine lintegral_mono fun w => ?_
    calc F i w * ENNReal.ofReal (heatKernel (1 / 2 - 0) (w.2 - w.1))
        = (ballInd w.2 * ENNReal.ofReal (w.2 i + 1)) *
          (unitDisk w.1 * ENNReal.ofReal (heatKernel (1 / 2 - 0) (w.2 - w.1))) := by
          simp only [hFdef]; ring
      _ ≤ 2 * (unitDisk w.1 * ENNReal.ofReal (heatKernel (1 / 2 - 0) (w.2 - w.1))) := by
          gcongr
          exact ballInd_mul_coord_le i w.2
  choose G hGm hGe using fun i => LimitProps.ae_lintegral_slab η hd hv hξ
    (by norm_num : (0 : ℝ) < 1 / 2) (hFm i) (hFc i)
  -- the ball mass
  have hBm : Measurable fun w : Plane × Plane => unitDisk w.1 * ballInd w.2 :=
    (measurable_unitDisk.comp measurable_fst).mul (measurable_ballInd.comp measurable_snd)
  have hBc : ∫⁻ w : Plane × Plane, unitDisk w.1 * ballInd w.2 *
      ENNReal.ofReal (heatKernel (1 / 2 - 0) (w.2 - w.1)) ≠ ⊤ := by
    rw [sub_zero, ← ballConst_eq]
    exact ballConst_ne_top
  obtain ⟨Gb, hGbm, hGbe⟩ := LimitProps.ae_lintegral_slab η hd hv hξ
    (by norm_num : (0 : ℝ) < 1 / 2) hBm hBc
  refine ⟨fun ω => WithLp.toLp 2 (fun i => (G i ω / Gb ω).toReal - 1), ?_, ?_⟩
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp ?_
    exact @measurable_pi_iff Ω (Fin 2) (fun _ => ℝ) (noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)) _
      _ |>.2 fun i => (((hGm i).div hGbm).ennreal_toReal.sub_const 1)
  · filter_upwards [ae_ballMass η hwn hd hv, hGe 0, hGe 1, hGbe] with ω ⟨h0, htop⟩ e0 e1 eb
    have eb' : ballMass η d v ξ ω = Gb ω := eb
    refine PiLp.ext fun i => ?_
    rw [bary_apply η hwn hd hv h0 htop i, eb']
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [← e0]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [← e1]

end KPZ.SHF.DiskMassProof
