module

public import Phi44Eps.Proofs.S17.Lower.Inputs
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.FirstMoment.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Phi44Eps.Proofs.Foundations.Kernels.Heat

/-!
# The gradient that is visible at a length: the bounds without a gain

Paper `paper/phi44eps.tex`, lines 6977–6987 and 7062–7071. For `b ≥ 0` the vector `𝒢_s = K_s^{1/2} E_{R,h}[∇U_b | h_s]` lies between `0` and `C K_s^{1/2} E_{R,h}[J_b | h_s]` (e.junc.flux, `grad_mem`). So
`E[𝒢_s(x)²] ≤ C² ∑_z K_s^{1/2}(x,z) E[J_b(z)²]` (`lintegral_sq_grad_le`), which gives (e.junc.nogain) (`lintegral_sqNorm_grad_le`) and the bound of the far sites in Step 5 (`lintegral_far_grad_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {M : ObsModel} {J : JunctionConstants} {c₁ Rmax R s κ : ℝ} {C : Consts} {h b : M.Fld}

/-- `𝒢_s = K_s^{1/2} E_{R,h}[∇U_b | h_s]` (line 6970), as a function of `h_s`. -/
@[expose] noncomputable def visGrad (M : ObsModel) (s R : ℝ) (h : M.Fld) (κ : ℝ) (b k : M.Fld) : M.Fld := M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) k

/-- `D_{R,h}(U_b)`. -/
@[expose] noncomputable def slowEnergy (M : ObsModel) (R : ℝ) (h : M.Fld) (κ : ℝ) (b : M.Fld) : ℝ :=
  M.energy (.ofReal R) h (M.slowGrad (.ofReal R) h κ b) (M.slowGrad (.ofReal R) h κ b)

theorem measurable_flux (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) : Measurable (M.flux R h κ b) := by
  have h1 := TwoScale.measurable_slowGrad R h κ b
  exact Measurable.of_eval fun x => Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp h1).const_mul _

theorem measurable_visGrad (hM : M.IsAdmissible) (hs : 0 < s) : Measurable (visGrad M s R h κ b) := by
  have h1 := NoiseLayer.measurable_condGrad hM hs (TwoScale.measurable_slowGrad (.ofReal R) h κ b)
  exact Measurable.of_eval fun x => Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp h1).const_mul _

section Signs

variable (hM : M.IsAdmissible) (hs : M.s₀ < s) (hsR : s ≤ R) (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ) (hb : 0 ≤ b)

include hM hs hsR hR hκ hb

omit hsR in
/-- The signs hold for the law of `η` given any observation, since these laws have positive densities. -/
theorem ae_signs (k : M.Fld) : ∀ᵐ η ∂M.etaLaw (.ofReal s) k, 0 ≤ M.slowGrad (.ofReal R) h κ b η ∧ 0 ≤ M.flux (.ofReal R) h κ b η := by
  have h1 := FastPart.isLongBase hM hR h
  exact (ObsResponse.etaLaw_ac hM (ObsResponse.isBase_ofReal hM hs k) h1.base).ae_le (((obsOrderSigns M hM _ h h1 κ hκ).1 b hb).2.1)

theorem ae_condFlux : ∀ᵐ k ∂M.obsLaw s (.ofReal R) h, (∀ x, Integrable (fun η => M.flux (.ofReal R) h κ b η x) (M.etaLaw (.ofReal s) k)) ∧
    0 ≤ M.condGrad s (M.slowGrad (.ofReal R) h κ b) k ∧ M.condGrad s (M.flux (.ofReal R) h κ b) k = M.mobility (.ofReal R) *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) k := by
  have hB := (FastPart.isLongBase hM hR h).base
  filter_upwards [(ObsResponse.energy_freezing hM hB hs (ENNReal.ofReal_le_ofReal hsR) (ObsForm.slow_hasGradient hM hB hκ b)).1] with k hk
  have hi := FirstMoment.integrable_gradient hM hk
  refine ⟨fun x => integrable_finsetSum _ fun y _ => (hi y).const_mul _, fun x => ?_, funext fun x => ?_⟩
  · exact integral_nonneg_of_ae ((ae_signs hM hs hR hκ hb k).mono fun η hη => hη.1 x)
  · exact (integral_finsetSum _ fun y _ => (hi y).const_mul _).trans (Finset.sum_congr rfl fun y _ => integral_const_mul _ _)

/-- **(e.junc.flux)**, line 6979. -/
theorem grad_mem (I : Inputs c₁ C J M Rmax) : ∀ᵐ k ∂M.obsLaw s (.ofReal R) h,
    0 ≤ visGrad M s R h κ b k ∧ visGrad M s R h κ b k ≤ C.pos • (M.smooth s *ᵥ M.condGrad s (M.flux (.ofReal R) h κ b) k) := by
  filter_upwards [ae_condFlux hM hs hsR hR hκ hb] with k ⟨_, h2, h3⟩
  refine ⟨fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M s x y) (h2 y), ?_⟩
  rw [h3]
  exact I.positive (.ofReal R) s _ (ENNReal.ofReal_le_ofReal (by linarith [hM.s₀_pos])) hs.le h2

end Signs

/-! ### The mean square of one component -/

private theorem sum_smooth (M : ObsModel) (s : ℝ) (y : TorusSite M.N) : ∑ x, M.smooth s x y = 1 :=
  ((Equiv.subRight y).sum_comp fun w => torusHeatKernel M.N (s ^ 2 / 2) w).trans (Kernels.sum_torusHeatKernel M.N _)

private theorem sum_smooth' (M : ObsModel) (s : ℝ) (x : TorusSite M.N) : ∑ y, M.smooth s x y = 1 :=
  ((Equiv.subLeft x).sum_comp fun w => torusHeatKernel M.N (s ^ 2 / 2) w).trans (Kernels.sum_torusHeatKernel M.N _)

private theorem sq_smooth_le (M : ObsModel) (s : ℝ) (u : M.Fld) (x : TorusSite M.N) : (M.smooth s *ᵥ u) x ^ 2 ≤ ∑ y, M.smooth s x y * u y ^ 2 := by
  have h1 := (convexOn_pow 2).map_sum_le (t := Finset.univ) (w := fun y => M.smooth s x y) (p := fun y => |u y|) (fun y _ => SmoothGrad.smooth_nonneg M s x y) (sum_smooth' M s x)
    fun y _ => abs_nonneg _
  simp only [smul_eq_mul, sq_abs] at h1
  refine le_trans (sq_le_sq.2 ?_) h1
  rw [abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M s x y) (abs_nonneg _))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (SmoothGrad.smooth_nonneg M s x y)]

private theorem ofReal_sq_integral_le {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f) :
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2) ≤ ∫⁻ x, .ofReal (f x ^ 2) ∂μ := by
  have e (y : ℝ) : ENNReal.ofReal (y ^ 2) = ‖y‖ₑ ^ 2 := by rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg y), Real.enorm_eq_ofReal_abs]
  simp only [e]
  exact (pow_le_pow_left' (enorm_integral_le_lintegral_enorm f) 2).trans (conditionalSquareSites μ hf.enorm)

/-- `E[J_b(z)²]`. -/
@[expose] noncomputable def fluxSq (M : ObsModel) (R : ℝ) (h : M.Fld) (κ : ℝ) (b : M.Fld) (z : TorusSite M.N) : ℝ≥0∞ := ∫⁻ η, .ofReal (M.flux (.ofReal R) h κ b η z ^ 2) ∂M.etaLaw (.ofReal R) h

theorem lintegral_sq_grad_le (I : Inputs c₁ C J M Rmax) (hs : M.s₀ < s) (hsR : s ≤ R) (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ) (hb : 0 ≤ b) (x : TorusSite M.N) :
    ∫⁻ k, .ofReal (visGrad M s R h κ b k x ^ 2) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal (C.pos ^ 2) * ∑ z, .ofReal (M.smooth s x z) * fluxSq M R h κ b z := by
  have hM := I.adm
  have h0 := hM.s₀_pos
  have mJ (z : TorusSite M.N) : Measurable fun η => M.flux (.ofReal R) h κ b η z := (measurable_pi_apply z).comp (measurable_flux _ _ _ _)
  let g (z : TorusSite M.N) (k : M.Fld) : ℝ≥0∞ := ∫⁻ η, .ofReal (M.flux (.ofReal R) h κ b η z ^ 2) ∂M.etaLaw (.ofReal s) k
  have mg (z : TorusSite M.N) : Measurable (g z) := measurableObsIntegralSites hM h0 hs.le ((mJ z).pow_const 2).ennreal_ofReal
  calc _ ≤ ∫⁻ k, .ofReal (C.pos ^ 2) * ∑ z, .ofReal (M.smooth s x z) * g z k ∂M.obsLaw s (.ofReal R) h := by
        refine lintegral_mono_ae ?_
        filter_upwards [grad_mem hM hs hsR hR hκ hb I] with k ⟨h1, h2⟩
        have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s) k
        have h3 : visGrad M s R h κ b k x ^ 2 ≤ C.pos ^ 2 * ∑ z, M.smooth s x z * M.condGrad s (M.flux (.ofReal R) h κ b) k z ^ 2 := by
          refine (pow_le_pow_left₀ (h1 x) (h2 x) 2).trans ?_
          rw [Pi.smul_apply, smul_eq_mul, mul_pow]
          exact mul_le_mul_of_nonneg_left (sq_smooth_le M s _ x) (sq_nonneg _)
        refine (ENNReal.ofReal_le_ofReal h3).trans ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (SmoothGrad.smooth_nonneg M s x z) (sq_nonneg _)]
        gcongr with z
        rw [ENNReal.ofReal_mul (SmoothGrad.smooth_nonneg M s x z)]
        gcongr
        exact ofReal_sq_integral_le (mJ z)
    _ = .ofReal (C.pos ^ 2) * ∑ z, .ofReal (M.smooth s x z) * ∫⁻ k, g z k ∂M.obsLaw s (.ofReal R) h := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun z _ => (mg z).const_mul _]
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun z _ => congrArg _ (obsIntegralTowerSites hM h h0 hs.le hsR ((mJ z).pow_const 2).ennreal_ofReal)

/-- `E[|J_b|²] ≤ 𝒟_{R,h}(U_b)`. -/
theorem sum_fluxSq_le (hM : M.IsAdmissible) (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ) : ∑ z, fluxSq M R h κ b z ≤ .ofReal (slowEnergy M R h κ b) := by
  have mJ (z : TorusSite M.N) : Measurable fun η => M.flux (.ofReal R) h κ b η z := (measurable_pi_apply z).comp (measurable_flux _ _ _ _)
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := slowPartForm M hM (.ofReal R) h (FastPart.isLongBase hM hR h).base κ hκ b
  unfold fluxSq
  rw [← lintegral_finsetSum _ fun z _ => ((mJ z).pow_const 2).ennreal_ofReal]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h2)
  rw [ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun η => Finset.sum_nonneg fun x _ => sq_nonneg _)]
  exact lintegral_congr fun η => (ENNReal.ofReal_sum_of_nonneg fun z _ => sq_nonneg _).symm

/-- **(e.junc.nogain)**, line 6985. -/
theorem lintegral_sqNorm_grad_le (I : Inputs c₁ C J M Rmax) (hs : M.s₀ < s) (hsR : s ≤ R) (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ) (hb : 0 ≤ b) :
    ∫⁻ k, .ofReal (sqNorm (visGrad M s R h κ b k)) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal (C.pos ^ 2 * slowEnergy M R h κ b) := by
  have mG (x : TorusSite M.N) : Measurable fun k => visGrad M s R h κ b k x := (measurable_pi_apply x).comp (measurable_visGrad I.adm (I.adm.s₀_pos.trans hs))
  have e (k : M.Fld) : ENNReal.ofReal (sqNorm (visGrad M s R h κ b k)) = ∑ x, .ofReal (visGrad M s R h κ b k x ^ 2) := ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _
  simp only [e]
  rw [lintegral_finsetSum _ fun x _ => ((mG x).pow_const 2).ennreal_ofReal]
  refine (Finset.sum_le_sum fun x _ => lintegral_sq_grad_le I hs hsR hR hκ hb x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul' le_rfl (le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) (sum_fluxSq_le I.adm hR hκ))
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun x _ => SmoothGrad.smooth_nonneg M s x z, sum_smooth, ENNReal.ofReal_one, one_mul]

/-! ### The far sites -/

private theorem sum_far_smooth_le (hs1 : 1 ≤ s) (hsR : s ≤ R) {a : ℝ} (z : TorusSite M.N) :
    ∑ x with a * R < torusNorm (x - z), M.smooth s x z ≤ TestVector.heatConst * Real.exp (-a) := by
  have hs0 : 0 < s := by linarith
  have h1 := TestVector.sum_exp_mul_heat_le M.N hs1 (by positivity : 0 ≤ s ^ 2 / 2) (by nlinarith)
  rw [← Equiv.sum_comp (Equiv.subRight z)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos a), Finset.sum_mul]
  refine le_trans ?_ h1
  refine le_trans (Finset.sum_le_sum fun x hx => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_)
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (SmoothGrad.smooth_nonneg M s x z)
    rw [Equiv.subRight_apply, le_div_iff₀ hs0]
    have h2 := (Finset.mem_filter.1 hx).2
    rcases le_total a 0 with ha | ha
    · exact (mul_nonpos_of_nonpos_of_nonneg ha hs0.le).trans (norm_nonneg _)
    · exact (mul_le_mul_of_nonneg_left hsR ha).trans h2.le
  · exact mul_nonneg (Real.exp_pos _).le (SmoothGrad.smooth_nonneg M s x z)

/-- **The gradient at the far sites** (lines 7062–7070). -/
theorem lintegral_far_grad_le (hCt : 0 ≤ C.tail) (I : Inputs c₁ C J M Rmax) (hs : M.s₀ < s) (hsR : s ≤ R) (hR : 4 * M.s₀ ≤ R) (hRm : R ≤ Rmax) (hκ : 0 < κ) (hκθ : κ ≤ M.θ) (hb : 0 ≤ b)
    (x₀ : TorusSite M.N) {a : ℝ} (ha : 1 ≤ a) :
    ∑ x with 2 * a * R < torusNorm (x - x₀), ∫⁻ k, .ofReal (visGrad M s R h κ b k x ^ 2) ∂M.obsLaw s (.ofReal R) h ≤
      .ofReal (C.pos ^ 2 * (C.tail * (R / M.s₀) ^ 5 * Real.exp (-(c₁ * a / 32)) * starNormSq (c₁ / 8) R x₀ b + TestVector.heatConst * Real.exp (-a) * slowEnergy M R h κ b)) := by
  have hM := I.adm
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hs1 : 1 ≤ s := by linarith [I.two_le]
  have mJ (z : TorusSite M.N) : Measurable fun η => M.flux (.ofReal R) h κ b η z := (measurable_pi_apply z).comp (measurable_flux _ _ _ _)
  have hstar : 0 ≤ starNormSq (c₁ / 8) R x₀ b := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hD : 0 ≤ slowEnergy M R h κ b := by
    obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := slowPartForm M hM (.ofReal R) h (FastPart.isLongBase hM hR h).base κ hκ b
    exact (integral_nonneg fun η => Finset.sum_nonneg fun x _ => sq_nonneg _).trans h2
  -- the flux far from `x₀`
  have h2j : (2 : ℝ) ^ Real.logb 2 a = a := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  obtain ⟨t1, t2⟩ := I.tail R h hR hRm κ hκ hκθ x₀ b hb (Real.logb 2 a) (Real.logb_nonneg (by norm_num) ha)
  rw [h2j] at t2
  have hfar : ∑ z with a * R < torusNorm (z - x₀), fluxSq M R h κ b z ≤ .ofReal (C.tail * (R / M.s₀) ^ 5 * Real.exp (-(c₁ * a / 32)) * starNormSq (c₁ / 8) R x₀ b) := by
    unfold fluxSq
    rw [← lintegral_finsetSum _ fun z _ => ((mJ z).pow_const 2).ennreal_ofReal]
    have hw (z : TorusSite M.N) : 0 ≤ torusNorm (z - x₀) / R := div_nonneg (norm_nonneg _) hR0.le
    calc _ ≤ ∫⁻ η, .ofReal (∑ x with a * R < torusNorm (x - x₀), (1 + torusNorm (x - x₀) / R) ^ 8 * M.flux (.ofReal R) h κ b η x ^ 2) ∂M.etaLaw (.ofReal R) h := by
          refine lintegral_mono fun η => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (by have := hw z; positivity) (sq_nonneg _)]
          exact Finset.sum_le_sum fun z _ => ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [hw z])))
      _ = .ofReal (∫ η, ∑ x with a * R < torusNorm (x - x₀), (1 + torusNorm (x - x₀) / R) ^ 8 * M.flux (.ofReal R) h κ b η x ^ 2 ∂M.etaLaw (.ofReal R) h) := by
          refine (ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun x _ => (t1 x).const_mul _) (.of_forall fun η => ?_)).symm
          exact Finset.sum_nonneg fun z _ => mul_nonneg (by have := hw z; positivity) (sq_nonneg _)
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (t2.trans_eq ?_)
          rw [show c₁ / 8 * a / 4 = c₁ * a / 32 by ring]
  set S : Finset (TorusSite M.N) := Finset.univ.filter fun x => 2 * a * R < torusNorm (x - x₀)
  have hK (z : TorusSite M.N) : ∑ x ∈ S, ENNReal.ofReal (M.smooth s x z) * fluxSq M R h κ b z ≤
      (if a * R < torusNorm (z - x₀) then fluxSq M R h κ b z else 0) + .ofReal (TestVector.heatConst * Real.exp (-a)) * fluxSq M R h κ b z := by
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun x _ => SmoothGrad.smooth_nonneg M s x z]
    split_ifs with hz
    · refine le_add_right (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_))
      rw [← sum_smooth M s z]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => SmoothGrad.smooth_nonneg M s x z
    · rw [zero_add]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_trans ?_ (sum_far_smooth_le hs1 hsR z))) le_rfl
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) fun x _ _ => SmoothGrad.smooth_nonneg M s x z
      have h1 := (Finset.mem_filter.1 hx).2
      have h2 : torusNorm (x - x₀) ≤ torusNorm (x - z) + torusNorm (z - x₀) := by simpa using FiniteSet.torusNorm_add_le (x - z) (z - x₀)
      linarith [not_lt.1 hz]
  refine (Finset.sum_le_sum fun x _ => lintegral_sq_grad_le I hs hsR hR hκ hb x).trans ?_
  have hH := TestVector.heatConst_pos
  rw [← Finset.mul_sum, Finset.sum_comm, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ TestVector.heatConst * Real.exp (-a))]
  refine mul_le_mul' le_rfl ((Finset.sum_le_sum fun z _ => hK z).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
  gcongr
  exact sum_fluxSq_le hM hR hκ

end Phi44Eps.Proofs.Lower
