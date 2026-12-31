module

public import Phi44Eps.Proofs.S17.Lower.Inputs
public import Phi44Eps.Proofs.S16.Fast.Inputs
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The random function in the far pairs

Paper `paper/phi44eps.tex`, Step 3, lines 7033–7041. For an increasing function `F` of `η` let `f(x) = cov_{ρ,h_ρ}(Y'_{K_s^{1/2}δ_x}, F)` (`farFun`; it is the function `f` of the paper, because `K_s^{1/2}` is the product of
`e^{(s²-ρ²)Δ/2}` and `K_ρ^{1/2}`). It is nonnegative, `E_{R,h}[f] ≤ K_s^{1/2} Ξ_R b` (`lintegral_farFun_le`), and its norm in `L⁴` is at most `C ρ^{-(3-α)/2} ‖F‖₄` (`eLpNorm_farFun_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

open FastPart (bump)

variable {M : ObsModel} {J : JunctionConstants} {c₁ Rmax R s ρ κ' : ℝ} {C : Consts} {h b : M.Fld} {F : M.Fld → ℝ}

/-- An increasing function `F` of `η` whose covariances with increasing observables are at most those of `X_b`. In the proof it is `X_b` or `U_b`. -/
structure IsFarObs (M : ObsModel) (R : ℝ) (h b : M.Fld) (F : M.Fld → ℝ) : Prop where
  measurable : Measurable F
  memLp : MemLp F 2 (M.etaLaw (.ofReal R) h)
  mono : AEMonotone (M.etaLaw (.ofReal R) h) F
  cov_le : ∀ c : M.Fld, 0 ≤ c → cov[M.obs c, F; M.etaLaw (.ofReal R) h] ≤ cov[M.obs c, M.obs b; M.etaLaw (.ofReal R) h]

/-- `f(x) = E_{ρ,h_ρ}[Y'_{K_s^{1/2}δ_x} F]`. -/
@[expose] noncomputable def farFun (M : ObsModel) (ρ s κ' : ℝ) (F : M.Fld → ℝ) (k : M.Fld) (x : TorusSite M.N) : ℝ := ∫ η, M.fast (.ofReal ρ) k κ' (bump M s x) η * F η ∂M.etaLaw (.ofReal ρ) k

/-- The kernel `K_s^{1/2} Ξ_R`. -/
@[expose] noncomputable def farKernel (M : ObsModel) (s R : ℝ) : M.Fld := fun x => (M.smooth s * M.xi (.ofReal R)) x 0

theorem bump_nonneg' (M : ObsModel) (s : ℝ) (x : TorusSite M.N) : 0 ≤ bump M s x := fun y => by
  rw [bump, Matrix.mulVec_single_one]
  exact SmoothGrad.smooth_nonneg M s y x

section Moments

variable (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hρR : ρ < R) (hκ' : 0 < κ') (hF : IsFarObs M R h b F)

include hM hρ hρR hκ' hF

theorem integrable_farFun (x : TorusSite M.N) : Integrable (fun k => farFun M ρ s κ' F k x) (M.obsLaw ρ (.ofReal R) h) := by
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  obtain ⟨hP, ν, hνM, hν, hmix⟩ := TwoScale.exists_kernel hM (FastPart.isLongBase hM (hρ.trans hρR.le) h).base hρ ((ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR)
  obtain ⟨Y, W, hY, -, eY, -⟩ := TwoScale.exists_joint hM hρ hκ' (measurable_const (a := bump M s x)) hν (integrable_const _ : Integrable (fun _ => sqNorm (bump M s x)) (M.obsLaw ρ (.ofReal R) h))
  have h2 := hF.memLp
  rw [hmix] at h2
  exact (TwoScale.tower_of hν hP (f := fun k η => M.fast (.ofReal ρ) k κ' (bump M s x) η * F η) (hY.integrable_mul (TwoScale.memLp_snd h2)) fun k => by
    filter_upwards [eY k] with η h1
    rw [h1]
    rfl).1.2

omit hκ' in
/-- For almost every `h_ρ` the function `F` is square integrable and increasing for the law given `h_ρ`. -/
theorem ae_farObs : ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, MemLp F 2 (M.etaLaw (.ofReal ρ) k) ∧ AEMonotone (M.etaLaw (.ofReal ρ) k) F := by
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hb := (FastPart.isLongBase hM (hρ.trans hρR.le) h).base
  obtain ⟨hP, ν, hνM, hν, hmix⟩ := TwoScale.exists_kernel hM hb hρ ((ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR)
  have h2 := hF.memLp
  rw [hmix] at h2
  filter_upwards [ObsResponse.ae_memLp h2] with k hk
  rw [hν] at hk
  obtain ⟨G, hG, e⟩ := hF.mono
  exact ⟨hk, G, hG, (ObsResponse.etaLaw_ac hM (ObsResponse.isBase_ofReal hM (by linarith) k) hb).ae_le e⟩

/-- `0 ≤ f(x) ≤ cov_{ρ,h_ρ}(X_{K_s^{1/2}δ_x}, F)`. -/
theorem ae_farFun_mem : ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, ∀ x, farFun M ρ s κ' F k x ∈ Set.Icc 0 (cov[M.obs (bump M s x), F; M.etaLaw (.ofReal ρ) k]) := by
  filter_upwards [ae_farObs hM hρ hρR hF] with k hk x
  have hL := FastPart.isLongBase hM hρ k
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
  have h1 := (((obsOrderSigns M hM _ k hL κ' hκ').1 _ (bump_nonneg' M s x)).2.2 F hk.1 hk.2).2
  rw [covariance_eq_sub (ObsResponse.memLp_fast hM hL.base κ' _) hk.1, ObsResponse.integral_fast hM hL.base hκ', zero_mul, sub_zero] at h1
  exact h1

/-- `E_{R,h}[f] ≤ K_s^{1/2} Ξ_R b` (line 7039). -/
theorem lintegral_farFun_le (hb : 0 ≤ b) (x : TorusSite M.N) :
    ∫⁻ k, .ofReal (farFun M ρ s κ' F k x) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal ((Matrix.circulant (farKernel M s R) *ᵥ b) x) := by
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hL := FastPart.isLongBase hM (hρ.trans hρR.le) h
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hc := fun c : M.Fld => ObsForm.memLp_obs hM hL.base c
  have hmono : AEMonotone (M.etaLaw (.ofReal R) h) (M.obs (bump M s x)) := ⟨_, ObsResponse.obs_monotone hM (bump_nonneg' M s x), .rfl⟩
  obtain ⟨i1, i2⟩ := obsOrderConditional M hM _ h hL ρ (by linarith) (ENNReal.ofReal_le_ofReal hρR.le) _ F (hc (bump M s x)) hF.memLp hmono hF.mono
  have h1 := ae_farFun_mem (s := s) hM hρ hρR hκ' hF
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_farFun hM hρ hρR hκ' hF x) (h1.mono fun k hk => (hk x).1)]
  refine ENNReal.ofReal_le_ofReal ((integral_mono_ae (integrable_farFun hM hρ hρR hκ' hF x) i1 (h1.mono fun k hk => (hk x).2)).trans (i2.2.trans ((hF.cov_le _ (bump_nonneg' M s x)).trans ?_)))
  have e (c : M.Fld) : M.obs c = fun η => ∑ w, c w * M.obs (Pi.single w 1) η := by
    funext η
    have h1 (w : TorusSite M.N) : M.obs (Pi.single w 1) η = M.θ⁻¹ * η w := by rw [ObsModel.obs, single_one_dotProduct]
    simp only [h1]
    rw [ObsModel.obs, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hxi := ((MobilityBounds.isConv_mobility M (.ofReal R)).smul M.θ⁻¹).add (((MobilityBounds.isConv_mobility M (.ofReal R)).mul (MobilityBounds.isConv_cov (M := M) (.ofReal R))).mul (MobilityBounds.isConv_mobility M (.ofReal R)))
  have hK := (MobilityBounds.isConv_heat (N := M.N) (s ^ 2 / 2)).mul hxi
  have e2 : Matrix.circulant (farKernel M s R) = M.smooth s * M.xi (.ofReal R) := by
    ext y z
    rw [Matrix.circulant_apply]
    exact (hK y z).symm
  rw [e2, e (bump M s x), e b, covariance_fun_sum_fun_sum (fun w => (hc _).const_mul _) fun z => (hc _).const_mul _]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
  have h3 := ((obsCovariance M hM _ h hL.base).2 w z).2.2
  have h4 : bump M s x w = M.smooth s x w := by
    rw [bump, Matrix.mulVec_single_one, Matrix.col_apply]
    exact congrFun (congrFun (SmoothGrad.smooth_transpose M s) x) w
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (SmoothGrad.smooth_nonneg M s x w) (hb z))
  linarith

omit hρR hF in
/-- `‖Y'_{K_s^{1/2}δ_x}‖₂ ≤ C ρ^{-(3-α)/2}`, by e.obs.moments and because `K_s^{1/2}` is an average of `K_ρ^{1/2}`. -/
theorem eLpNorm_fast_bump_le (I : Inputs c₁ C J M Rmax) (hρm : ρ ≤ Rmax) (hC : 0 ≤ C.linear) (hρs : ρ ≤ s) (k : M.Fld) (x : TorusSite M.N) :
    eLpNorm (M.fast (.ofReal ρ) k κ' (bump M s x)) 2 (M.etaLaw (.ofReal ρ) k) ≤ .ofReal (2 * C.linear * ρ ^ (-((3 - M.α) / 2))) := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hL := FastPart.isLongBase hM hρ k
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
  have h1 := (slowPartMoments M hM _ k hL.base κ' hκ' (bump M s x) 2 one_le_two (by simp)).2.1
  have h2 : eLpNorm (M.centred (.ofReal ρ) k (bump M s x)) 2 (M.etaLaw (.ofReal ρ) k) ≤ eLpNorm (M.centred (.ofReal ρ) k (bump M s x)) 4 (M.etaLaw (.ofReal ρ) k) := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hq : 0 ≤ C.linear * ρ ^ (-((3 - M.α) / 2)) := mul_nonneg hC (Real.rpow_nonneg hρ0.le _)
  have e : M.centred (.ofReal ρ) k (bump M s x) = ∑ w, TestVector.gapKernel M ρ s w x • M.centred (.ofReal ρ) k (M.smooth ρ *ᵥ Pi.single w 1) := by
    have e1 : bump M s x = ∑ w, TestVector.gapKernel M ρ s w x • (M.smooth ρ *ᵥ Pi.single w 1) := by
      funext y
      rw [bump, TestVector.smooth_eq M ρ s, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul, mul_comm]
    have hi (c : M.Fld) : Integrable (M.obs c) (M.etaLaw (.ofReal ρ) k) := (ObsForm.memLp_obs hM hL.base c).integrable one_le_two
    have e2 (η : M.Fld) : M.obs (bump M s x) η = ∑ w, TestVector.gapKernel M ρ s w x * M.obs (M.smooth ρ *ᵥ Pi.single w 1) η := by
      rw [e1]
      simp only [ObsModel.obs, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    funext η
    rw [Finset.sum_apply]
    simp only [ObsModel.centred, e2, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [integral_finsetSum _ fun w _ => (hi _).const_mul _]
    simp only [integral_const_mul]
  have h3 : eLpNorm (M.centred (.ofReal ρ) k (bump M s x)) 4 (M.etaLaw (.ofReal ρ) k) ≤ .ofReal (C.linear * ρ ^ (-((3 - M.α) / 2))) := by
    rw [e]
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    calc _ ≤ ∑ w, ENNReal.ofReal (TestVector.gapKernel M ρ s w x) * .ofReal (C.linear * ρ ^ (-((3 - M.α) / 2))) := Finset.sum_le_sum fun w _ => by
          rw [eLpNorm_const_smul, Real.enorm_of_nonneg (TestVector.gapKernel_nonneg hρ0.le hρs w x)]
          exact mul_le_mul_right ((I.linear ρ k hρ hρm).2 w) _
      _ = _ := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun w _ => TestVector.gapKernel_nonneg hρ0.le hρs w x, TestVector.sum_gapKernel_left, ENNReal.ofReal_one, one_mul]
  refine h1.trans ((mul_le_mul_right (h2.trans h3) 2).trans_eq ?_)
  rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- `‖f(x)‖₄ ≤ C ρ^{-(3-α)/2} ‖F‖₄` (line 7040). -/
theorem eLpNorm_farFun_le (I : Inputs c₁ C J M Rmax) (hρm : ρ ≤ Rmax) (hC : 0 ≤ C.linear) (hρs : ρ ≤ s) (x : TorusSite M.N) :
    eLpNorm (fun k => farFun M ρ s κ' F k x) 4 (M.obsLaw ρ (.ofReal R) h) ≤ .ofReal (2 * C.linear * ρ ^ (-((3 - M.α) / 2))) * eLpNorm F 4 (M.etaLaw (.ofReal R) h) := by
  have h0 := hM.s₀_pos
  set A : ℝ≥0∞ := .ofReal (2 * C.linear * ρ ^ (-((3 - M.α) / 2)))
  have mF : Measurable fun η => ‖F η‖ₑ := hF.measurable.enorm
  have hi := integrable_farFun (s := s) hM hρ hρR hκ' hF x
  have e4 {μ : Measure M.Fld} {G : M.Fld → ℝ} (hG : AEStronglyMeasurable G μ) : eLpNorm G 4 μ ^ 4 = ∫⁻ k, ‖G k‖ₑ ^ 4 ∂μ := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := G) (p := 4) (by norm_num) hG
    norm_num at h1
    exact_mod_cast h1
  have hpt (k : M.Fld) (hk : MemLp F 2 (M.etaLaw (.ofReal ρ) k)) : ‖farFun M ρ s κ' F k x‖ₑ ^ 4 ≤ A ^ 4 * ∫⁻ η, ‖F η‖ₑ ^ 4 ∂M.etaLaw (.ofReal ρ) k := by
    have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
    have hL := FastPart.isLongBase hM hρ k
    have m1 := (ObsResponse.memLp_fast hM hL.base κ' (bump M s x)).aestronglyMeasurable
    have h1 : ‖farFun M ρ s κ' F k x‖ₑ ≤ eLpNorm (M.fast (.ofReal ρ) k κ' (bump M s x)) 2 (M.etaLaw (.ofReal ρ) k) * eLpNorm F 2 (M.etaLaw (.ofReal ρ) k) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      simp only [enorm_mul]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two m1.enorm mF.aemeasurable).trans_eq ?_
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top m1, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hk.aestronglyMeasurable]
      simp
    have h2 := h1.trans (mul_le_mul' (eLpNorm_fast_bump_le hM hρ hκ' I hρm hC hρs k x) (eLpNorm_le_eLpNorm_of_exponent_le (q := 4) (by norm_num)))
    refine (pow_le_pow_left' h2 4).trans_eq ?_
    rw [mul_pow, e4 hF.measurable.aestronglyMeasurable]
  have h1 : eLpNorm (fun k => farFun M ρ s κ' F k x) 4 (M.obsLaw ρ (.ofReal R) h) ^ 4 ≤ (A * eLpNorm F 4 (M.etaLaw (.ofReal R) h)) ^ 4 := by
    rw [mul_pow, e4 hi.aestronglyMeasurable, e4 hF.measurable.aestronglyMeasurable, ObsModel.etaLaw, ← obsIntegralTowerSites hM h h0 (by linarith : M.s₀ ≤ ρ) hρR.le (mF.pow_const 4),
      ← lintegral_const_mul _ (measurableObsIntegralSites hM h0 (by linarith : M.s₀ ≤ ρ) (mF.pow_const 4))]
    exact lintegral_mono_ae ((ae_farObs hM hρ hρR hF).mono fun k hk => hpt k hk.1)
  exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 h1

end Moments

/-! ### The two functions and the kernel -/

/-- `X_b - E[X_b]` is such a function. -/
theorem isFarObs_centred (hM : M.IsAdmissible) (hR : 4 * M.s₀ ≤ R) (hb : 0 ≤ b) : IsFarObs M R h b (M.centred (.ofReal R) h b) := by
  have hL := FastPart.isLongBase hM hR h
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hc := ObsForm.memLp_obs hM hL.base b
  refine ⟨TwoScale.measurable_centred _ _ _, hc.sub (memLp_const _), ⟨_, fun η η' hη => sub_le_sub_right (ObsResponse.obs_monotone hM hb hη) _, .rfl⟩, fun c _ => ?_⟩
  exact (covariance_sub_const_right (hc.integrable one_le_two) _).le

/-- `U_b` is such a function. -/
theorem isFarObs_slow (hM : M.IsAdmissible) (hR : 4 * M.s₀ ≤ R) {κ : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) : IsFarObs M R h b (M.slow (.ofReal R) h κ b) := by
  have hL := FastPart.isLongBase hM hR h
  have h1 := (obsOrderSigns M hM _ h hL κ hκ).1 b hb
  refine ⟨TwoScale.measurable_slow _ _ _ _, ObsResponse.memLp_slow _ _ _ _, h1.1, fun c hc => ?_⟩
  have h2 := (h1.2.2 (M.obs c) (ObsForm.memLp_obs hM hL.base c) ⟨_, ObsResponse.obs_monotone hM hc, .rfl⟩).1.2
  rwa [covariance_comm, covariance_comm (M.obs c)]

/-- `K_s^{1/2} Ξ_R` has range `R` and mass `O(R^α)`. -/
theorem hasRange_farKernel (I : Inputs c₁ C J M Rmax) (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (hs1 : 1 ≤ s) (hsR : s ≤ R) (hR : 4 * M.s₀ ≤ R) (hRm : R ≤ Rmax) :
    HasRange c₁ R (TestVector.heatConst * C.cov * R ^ M.α) (farKernel M s R) := by
  have h0 := I.adm.s₀_pos
  have hR0 : 0 < R := by linarith
  obtain ⟨x0, x1⟩ := I.cov R (by linarith) hRm
  have k0 (x : TorusSite M.N) : 0 ≤ M.smooth s x 0 := SmoothGrad.smooth_nonneg M s x 0
  have hK : MobilityBounds.IsConv (M.smooth s) := MobilityBounds.isConv_heat (N := M.N) (s ^ 2 / 2)
  have hxi : MobilityBounds.IsConv (M.xi (.ofReal R)) :=
    ((MobilityBounds.isConv_mobility M (.ofReal R)).smul M.θ⁻¹).add (((MobilityBounds.isConv_mobility M (.ofReal R)).mul (MobilityBounds.isConv_cov (M := M) (.ofReal R))).mul (MobilityBounds.isConv_mobility M (.ofReal R)))
  refine ⟨fun x => ?_, ?_⟩
  · rw [farKernel, Matrix.mul_apply]
    refine Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M s x y) (x0 y)
  have ha : 0 ≤ 2 * c₁ / R := by positivity
  have h1 := MobilityBounds.IsConv.mass_mul_le hK k0 x0 ha
  have h2 : MobilityBounds.mass (2 * c₁ / R) (M.smooth s) ≤ TestVector.heatConst := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (TestVector.sum_exp_mul_heat_le M.N (hs1.trans hsR) (by positivity : 0 ≤ s ^ 2 / 2) (by nlinarith))
    have e : M.smooth s x 0 = torusHeatKernel M.N (s ^ 2 / 2) x := MobilityBounds.heat_apply_zero _ _
    rw [e]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (e ▸ k0 x)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [FiniteSet.torusNorm_nonneg x]) hR0.le
  have h3 : MobilityBounds.mass (2 * c₁ / R) (M.xi (.ofReal R)) ≤ C.cov * R ^ M.α := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) x1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (x0 x)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [FiniteSet.torusNorm_nonneg x]) hR0.le
  have h4 : 0 ≤ MobilityBounds.mass (2 * c₁ / R) (M.xi (.ofReal R)) := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (x0 x)
  calc ∑ x, farKernel M s R x * Real.exp (2 * c₁ * torusNorm x / R) = MobilityBounds.mass (2 * c₁ / R) (M.smooth s * M.xi (.ofReal R)) :=
        Finset.sum_congr rfl fun x _ => by rw [farKernel, mul_comm, div_mul_eq_mul_div]
    _ ≤ TestVector.heatConst * (C.cov * R ^ M.α) := h1.trans (mul_le_mul h2 h3 h4 TestVector.heatConst_pos.le)
    _ = _ := (mul_assoc _ _ _).symm

end Phi44Eps.Proofs.Lower
