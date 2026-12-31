module

public import Phi44Eps.Proofs.S16.Fast.Inputs
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S16.Flux.Moments
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Order.Rate
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.Slopes.Length

/-!
# The slow part of one site

Paper `paper/phi44eps.tex`, lines 6756–6766 and 6790–6795. For `Ũ_z = U_{K_ρ^{1/2}δ_z}` under `E_{ρ,h}`: the energy is at most `C κ ρ^{α-3}`, the norm in `L⁴` is at most `C ρ^{-(3-α)/2}`, and
`0 ≤ cov(Ũ_z, Ũ_{z'}) ≤ C ρ^{α-3} e_ρ(z-z')`, because the functions `Ũ_z` are increasing.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FastPart

open ObsForm ObsResponse

variable {M : ObsModel}

/-- The base `(ρ,h)`. -/
theorem isLongBase (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (h : M.Fld) : M.IsLongBase (.ofReal ρ) h :=
  ⟨isBase_ofReal hM (by linarith [hM.s₀_pos]) h, ENNReal.ofReal_le_ofReal hρ⟩

theorem bump_nonneg (M : ObsModel) (ρ : ℝ) (z : TorusSite M.N) : 0 ≤ bump M ρ z := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M ρ x y) (by
  by_cases hy : y = z
  · subst hy; simp
  · simp [hy])

theorem bump_apply (M : ObsModel) (ρ : ℝ) (x z : TorusSite M.N) : bump M ρ z x = M.smooth ρ x z := by
  rw [bump, Matrix.mulVec_single_one, Matrix.col_apply]

theorem memLp_slowSite (ρ : ℝ) (h : M.Fld) (κ : ℝ) (z : TorusSite M.N) : MemLp (slowSite M ρ h κ z) 2 (M.etaLaw (.ofReal ρ) h) := memLp_slow _ _ _ _

theorem slowSite_mono (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (h : M.Fld) {κ : ℝ} (hκ : 0 < κ) (z : TorusSite M.N) : AEMonotone (M.etaLaw (.ofReal ρ) h) (slowSite M ρ h κ z) :=
  slow_mono hM (isLongBase hM hρ h).base hκ (bump_nonneg M ρ z)

/-- The covariance of two linear observables at `K_ρ^{1/2}δ_z` and `K_ρ^{1/2}δ_{z'}`. -/
private theorem cov_obs_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hI : Inputs c₁ C M Rmax) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ Rmax) (h : M.Fld) (z z' : TorusSite M.N) :
    cov[M.obs (bump M ρ z), M.obs (bump M ρ z'); M.etaLaw (.ofReal ρ) h] ≤ C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (z - z') := by
  have hb := (isLongBase hM hρ h).base
  have hP := isProbabilityMeasure_etaLaw hM (.ofReal ρ) h
  refine le_trans ?_ ((hI.static ρ hρ hR).1 z z')
  have e (b : M.Fld) : M.obs b = fun η => ∑ x, b x * M.obs (Pi.single x 1) η := by
    funext η
    simp only [ObsModel.obs, single_one_dotProduct]
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hs (x y : TorusSite M.N) : M.smooth ρ x y = M.smooth ρ y x := (congrFun (congrFun (SmoothGrad.smooth_transpose M ρ) x) y).symm
  have hm (b : M.Fld) (x : TorusSite M.N) : MemLp (fun η => b x * M.obs (Pi.single x 1) η) 2 (M.etaLaw (.ofReal ρ) h) := (memLp_obs hM hb _).const_mul _
  rw [e (bump M ρ z), e (bump M ρ z'), covariance_fun_sum_fun_sum (hm _) (hm _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, bump_apply]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((obsCovariance M hM _ h hb).2 x y).2.2 (SmoothGrad.smooth_nonneg M ρ x z)) (SmoothGrad.smooth_nonneg M ρ y z')
  refine h1.trans_eq ?_
  rw [hs z x]
  ring

/-- `0 ≤ cov(Ũ_z, Ũ_{z'}) ≤ C ρ^{α-3} e_ρ(z-z')` (line 6793). -/
theorem cov_slowSite_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hI : Inputs c₁ C M Rmax) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ Rmax) (h : M.Fld) {κ : ℝ} (hκ : 0 < κ) (z z' : TorusSite M.N) :
    cov[slowSite M ρ h κ z, slowSite M ρ h κ z'; M.etaLaw (.ofReal ρ) h] ≤ C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (z - z') := by
  have hb := (isLongBase hM hρ h).base
  have h1 := (covariance_mem_Icc hM hb hκ (bump_nonneg M ρ z) (memLp_slowSite ρ h κ z') (slowSite_mono hM hρ h hκ z')).1.2
  have h2 := (covariance_mem_Icc hM hb hκ (bump_nonneg M ρ z') (memLp_obs hM hb (bump M ρ z)) ⟨_, obs_monotone hM (bump_nonneg M ρ z), Filter.EventuallyEq.rfl⟩).1.2
  rw [covariance_comm, covariance_comm (M.obs (bump M ρ z'))] at h2
  exact h1.trans (h2.trans (cov_obs_le hM hI hρ hR h z z'))

/-- The energy of `Ũ_z` is at most `C κ ρ^{α-3}` (line 6764). -/
theorem energy_slowSite_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hI : Inputs c₁ C M Rmax) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ Rmax) (h : M.Fld) {κ : ℝ} (hκ : 0 < κ) (z : TorusSite M.N) :
    M.HasGradient (.ofReal ρ) h (slowSite M ρ h κ z) (M.slowGrad (.ofReal ρ) h κ (bump M ρ z)) ∧
    M.energy (.ofReal ρ) h (M.slowGrad (.ofReal ρ) h κ (bump M ρ z)) (M.slowGrad (.ofReal ρ) h κ (bump M ρ z)) ≤ κ * (C * ρ ^ (M.α - 3)) := by
  have hb := (isLongBase hM hρ h).base
  refine ⟨slow_hasGradient hM hb hκ _, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, h1⟩ := slowPartForm M hM _ h hb κ hκ (bump M ρ z)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
  have h2 := (((responseRate M hM _ h hb (bump M ρ z)).1 κ hκ).2.2.2.2).2
  rw [← covariance_self (memLp_obs hM hb _).aestronglyMeasurable.aemeasurable] at h2
  refine (h2.trans (cov_obs_le hM hI hρ hR h z z)).trans_eq ?_
  rw [sub_self, decayWeight]
  rw [FiniteSet.torusNorm_zero]
  simp

/-- The fourth moment of `Ũ_z` (line 6772). -/
theorem fourth_slowSite_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hC : 0 ≤ C) (hI : Inputs c₁ C M Rmax) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ Rmax) (h : M.Fld) {κ : ℝ} (hκ : 0 < κ)
    (z : TorusSite M.N) : Integrable (fun η => slowSite M ρ h κ z η ^ 4) (M.etaLaw (.ofReal ρ) h) ∧
      ∫ η, slowSite M ρ h κ z η ^ 4 ∂M.etaLaw (.ofReal ρ) h ≤ (C * ρ ^ (-((3 - M.α) / 2))) ^ 4 := by
  have hb := (isLongBase hM hρ h).base
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  obtain ⟨h1, -, h2⟩ := slowPartMoments M hM _ h hb κ hκ (bump M ρ z) 4 (by norm_num) (by norm_num)
  have h3 := h1.trans ((hI.static ρ hρ hR).2.2 h z)
  exact FluxBounds.integral_pow_four_le (mul_nonneg hC (Real.rpow_nonneg hρ0.le _)) (memLp_iff.2 (h1.trans_lt h2)) h3

end Phi44Eps.Proofs.FastPart
