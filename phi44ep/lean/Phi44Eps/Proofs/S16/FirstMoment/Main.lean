module

public import Phi44Eps.Statements.S16.Flux
import Phi44Eps.Proofs.S16.FirstMoment.Gradient
import Phi44Eps.Proofs.S16.FirstMoment.Kernel
import Phi44Eps.Proofs.S16.FirstMoment.SpinMean
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Positive
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs

/-!
# First moments of gradients (Lemma 16.11)

Paper `paper/phi44eps.tex`, `l.obs.first`, lines 6618–6637. The target is `gradientFirstMoment`. For `F = X_b` and `F = U_b` the mean of `∂E_{s,h_s}[F]` is at most `G_RΣ_R b + θ⁻¹ E_{R,h}[∇F]` (`mean_le`). For `X_b` the last
term is `θ⁻¹ b`, and for `U_b` it is, after smoothing, at most `C θ⁻¹ K_s^{1/2} E_{R,h}[J_b] ≤ C K_s^{1/2} Ξ_R b` by Lemma 16.1(ii). So the kernel is a multiple of that of `K_s^{1/2}(θ⁻¹ + G_RΣ_R + Ξ_R)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace FirstMoment

open MobilityBounds ObsForm

variable {M : ObsModel} {R : ℝ} {h : M.Fld}

private theorem mulVec_mono {A : M.Mat} (hA : ∀ x y, 0 ≤ A x y) {v w : M.Fld} (hvw : v ≤ w) : A *ᵥ v ≤ A *ᵥ w := fun x =>
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hvw y) (hA x y)

private theorem smooth_nonneg (s : ℝ) (x y : TorusSite M.N) : 0 ≤ M.smooth s x y := by
  rw [← heat_half]
  exact heat_nonneg (by positivity) x y

/-- The mean of the gradient, for a function `F` whose covariances with increasing functions are at most those of `X_b` (lines 6628–6632). -/
private theorem mean_le (hM : M.IsAdmissible) (hR : M.IsLongBase (.ofReal R) h) (hR0 : 0 < R) {b : M.Fld} (h0 : 0 ≤ b) {s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ R) {F : M.Fld → ℝ}
    {V : M.Fld → M.Fld} (hF : M.HasGradient (.ofReal R) h F V) (hFm : AEMonotone (M.etaLaw (.ofReal R) h) F)
    (hc : ∀ x, cov[spinMean M x, F; M.etaLaw (.ofReal R) h] ≤ cov[spinMean M x, M.obs b; M.etaLaw (.ofReal R) h]) (x : TorusSite M.N) :
    ∫ k, M.meanGrad (.ofReal s) F k x ∂M.obsLaw s (.ofReal R) h ≤ ((M.cov (.ofReal R) * M.mobility (.ofReal R)) *ᵥ b) x + M.θ⁻¹ * ∫ η, V η x ∂M.etaLaw (.ofReal R) h := by
  refine ((meanGrad_first hM hR hs (ENNReal.ofReal_le_ofReal hsR) hF hFm).2 x).2.trans (add_le_add ((hc x).trans ?_) le_rfl)
  rw [covariance_spinMean_obs hM hR.base]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (h0 y)
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (covAt_bounds hM hR0 h x z).2 (ObsResponse.mobility_nonneg hM hR.base z y)

/-- The two bounds of the gradient term, for `X_b` and `U_b`, after smoothing. -/
private theorem smooth_le {C : ℝ} (hC : 0 < C) {s : ℝ} {b v : M.Fld} (h0 : 0 ≤ b) (hG : ∀ x y, 0 ≤ M.cov (.ofReal R) x y)
    (hS : ∀ x y, 0 ≤ M.mobility (.ofReal R) x y)
    (hv : M.smooth s *ᵥ (M.θ⁻¹ • v) ≤ (1 + C) • (M.smooth s *ᵥ (M.θ⁻¹ • b + M.xi (.ofReal R) *ᵥ b))) :
    M.smooth s *ᵥ ((M.cov (.ofReal R) * M.mobility (.ofReal R)) *ᵥ b + M.θ⁻¹ • v) ≤ Matrix.circulant (fun x => (1 + C) * firstMat M s R x 0) *ᵥ b := by
  have h1 : Matrix.circulant (fun x => (1 + C) * firstMat M s R x 0) = (1 + C) • firstMat M s R := by
    ext x y
    rw [Matrix.circulant_apply, Matrix.smul_apply, smul_eq_mul, isConv_firstMat s R x y]
  have h2 : 0 ≤ M.smooth s *ᵥ ((M.cov (.ofReal R) * M.mobility (.ofReal R)) *ᵥ b) := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (smooth_nonneg s x y) (Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (hG y w) (hS w z)) (h0 z))
  have h3 : sumMat M R *ᵥ b = (M.cov (.ofReal R) * M.mobility (.ofReal R)) *ᵥ b + (M.θ⁻¹ • b + M.xi (.ofReal R) *ᵥ b) := by
    rw [sumMat, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  rw [h1, Matrix.smul_mulVec, firstMat, ← Matrix.mulVec_mulVec b (M.smooth s) (sumMat M R), h3, Matrix.mulVec_add, Matrix.mulVec_add, smul_add]
  refine add_le_add (fun x => ?_) hv
  rw [Pi.smul_apply, smul_eq_mul]
  exact le_mul_of_one_le_left (h2 x) (by linarith)

end FirstMoment

open FirstMoment MobilityBounds ObsForm ObsResponse

/-- **Lemma 16.11, First moments** (`Phi44Eps.GradientFirstMoment.Stmt`, line 6619). -/
theorem gradientFirstMoment : Phi44Eps.GradientFirstMoment.Stmt := by
  refine forObsSettings_of kernelBound obsMobilityPositive fun c₁ C₀ C hc _ hC₀ hC => ⟨(1 + C) * C₀, by positivity, fun M _ Rmax hM hs2 _ hker hpos R s hs hsR hRm => ?_⟩
  have hs0 := hM.s₀_pos
  have hθ := θ_pos hM
  have hR0 : 0 < R := by linarith
  have hss : M.s₀ < s := by linarith
  obtain ⟨⟨hk0, hk1⟩, hk2⟩ := hker s R hs hsR hRm
  refine ⟨fun x => (1 + C) * firstMat M s R x 0, ⟨fun x => mul_nonneg (by positivity) (hk0 x), ?_⟩, fun h κ hκ hκθ b h0 F hF => ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum]
    simp only [mul_assoc] at hk1
    exact mul_le_mul_of_nonneg_left hk1 (by positivity)
  intro f
  have hR : M.IsLongBase (.ofReal R) h := ⟨isBase_ofReal hM (by linarith) h, ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hb := hR.base
  have hPo := isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hS := ObsResponse.mobility_nonneg hM hb
  have hG (x y : TorusSite M.N) : 0 ≤ M.cov (.ofReal R) x y := (covAt_bounds hM hR0 0 x y).1
  have hxi (x y : TorusSite M.N) : 0 ≤ M.xi (.ofReal R) x y := ((obsCovariance M hM _ h hb).2 x y).2.1.trans ((obsCovariance M hM _ h hb).2 x y).2.2
  have hxib : 0 ≤ M.xi (.ofReal R) *ᵥ b := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hxi x y) (h0 y)
  -- a gradient of `F`, and the bound of its mean after smoothing
  obtain ⟨V, hV, hFm, hcov, hv⟩ : ∃ V : M.Fld → M.Fld, M.HasGradient (.ofReal R) h F V ∧ AEMonotone (M.etaLaw (.ofReal R) h) F ∧
      (∀ x, cov[spinMean M x, F; M.etaLaw (.ofReal R) h] ≤ cov[spinMean M x, M.obs b; M.etaLaw (.ofReal R) h]) ∧
      M.smooth s *ᵥ (M.θ⁻¹ • fun x => ∫ η, V η x ∂M.etaLaw (.ofReal R) h) ≤ (1 + C) • (M.smooth s *ᵥ (M.θ⁻¹ • b + M.xi (.ofReal R) *ᵥ b)) := by
    rcases hF with rfl | rfl
    · refine ⟨fun _ => b, obs_hasGradient hM hb b, ⟨_, obs_monotone hM h0, Filter.EventuallyEq.rfl⟩, fun x => le_rfl, fun x => ?_⟩
      simp only [integral_const, probReal_univ, one_smul]
      have h1 : M.smooth s *ᵥ (M.θ⁻¹ • b) ≤ M.smooth s *ᵥ (M.θ⁻¹ • b + M.xi (.ofReal R) *ᵥ b) := mulVec_mono (smooth_nonneg s) (le_add_of_nonneg_right hxib)
      have h2 : 0 ≤ M.smooth s *ᵥ (M.θ⁻¹ • b) := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (smooth_nonneg s x y) (mul_nonneg (inv_nonneg.2 hθ.le) (h0 y))
      exact (h1 x).trans (le_mul_of_one_le_left ((h2 x).trans (h1 x)) (by linarith))
    · have hmono := slow_mono hM hb hκ h0
      refine ⟨_, slow_hasGradient hM hb hκ b, hmono, fun x => ?_, ?_⟩
      · rw [covariance_comm, covariance_comm (spinMean M x)]
        exact (covariance_mem_Icc hM hb hκ h0 (memLp_spinMean hM hb x) ⟨_, spinMean_mono hM x, Filter.EventuallyEq.rfl⟩).1.2
      · set v : M.Fld := fun x => ∫ η, M.slowGrad (.ofReal R) h κ b η x ∂M.etaLaw (.ofReal R) h
        have hv0 : 0 ≤ v := fun x => integral_nonneg_of_ae ((gradient_nonneg hM hb (slow_hasGradient hM hb hκ b) hmono).mono fun η hη => hη x)
        have h1 := hpos (.ofReal R) s (M.θ⁻¹ • v) (ENNReal.ofReal_le_ofReal (by linarith)) hss.le (smul_nonneg (inv_nonneg.2 hθ.le) hv0)
        have h2 : M.mobility (.ofReal R) *ᵥ (M.θ⁻¹ • v) ≤ M.θ⁻¹ • b + M.xi (.ofReal R) *ᵥ b := fun x => by
          have h3 : (M.mobility (.ofReal R) *ᵥ v) x ≤ κ * (M.xi (.ofReal R) *ᵥ b) x := mobility_mean_slowGrad_le hM hR hκ h0 x
          have h4 : κ * (M.xi (.ofReal R) *ᵥ b) x ≤ M.θ * (M.xi (.ofReal R) *ᵥ b) x := mul_le_mul_of_nonneg_right hκθ (hxib x)
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
          have h5 : M.θ⁻¹ * (M.mobility (.ofReal R) *ᵥ v) x ≤ (M.xi (.ofReal R) *ᵥ b) x := (inv_mul_le_iff₀ hθ).2 (h3.trans h4)
          exact h5.trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hθ.le) (h0 x)))
        have h6 : 0 ≤ M.smooth s *ᵥ (M.θ⁻¹ • b + M.xi (.ofReal R) *ᵥ b) := fun x =>
          Finset.sum_nonneg fun y _ => mul_nonneg (smooth_nonneg s x y) (add_nonneg (mul_nonneg (inv_nonneg.2 hθ.le) (h0 y)) (hxib y))
        intro x
        refine (h1 x).trans ?_
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul (by linarith) (mulVec_mono (smooth_nonneg s) h2 x) (Finset.sum_nonneg fun y _ => mul_nonneg (smooth_nonneg s x y)
          (mobility_mulVec_nonneg hM hb (smul_nonneg (inv_nonneg.2 hθ.le) hv0) y)) (by positivity)
  obtain ⟨g0, g1⟩ := meanGrad_first hM hR hss (ENNReal.ofReal_le_ofReal hsR) hV hFm
  have hi (x : TorusSite M.N) : Integrable (fun k' => f k' x) (M.obsLaw s (.ofReal R) h) := integrable_finsetSum _ fun y _ => (g1 y).1.const_mul _
  have hle (x : TorusSite M.N) : ∫ k', f k' x ∂M.obsLaw s (.ofReal R) h ≤ (Matrix.circulant (fun x => (1 + C) * firstMat M s R x 0) *ᵥ b) x := by
    have e : ∫ k', f k' x ∂M.obsLaw s (.ofReal R) h = (M.smooth s *ᵥ fun y => ∫ k', M.meanGrad (.ofReal s) F k' y ∂M.obsLaw s (.ofReal R) h) x :=
      (integral_finsetSum _ fun y _ => (g1 y).1.const_mul _).trans (Finset.sum_congr rfl fun y _ => integral_const_mul _ _)
    rw [e]
    exact (mulVec_mono (smooth_nonneg s) (fun y => mean_le hM hR hR0 h0 hss hsR hV hFm hcov y) x).trans (smooth_le hC h0 hG hS hv x)
  refine ⟨g0.mono fun k hk x => Finset.sum_nonneg fun y _ => mul_nonneg (smooth_nonneg s x y) (hk y), hi, hle, fun z hz x => (hle x).trans ?_⟩
  have h1 : (Matrix.circulant (fun x => (1 + C) * firstMat M s R x 0) *ᵥ b) x = (1 + C) * (firstMat M s R * M.smooth R) x z := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Matrix.circulant_apply, isConv_firstMat s R x y, mul_assoc]
  rw [h1, mul_assoc (1 + C), mul_assoc (1 + C)]
  exact mul_le_mul_of_nonneg_left (hk2 x z) (by positivity)

end Phi44Eps.Proofs
