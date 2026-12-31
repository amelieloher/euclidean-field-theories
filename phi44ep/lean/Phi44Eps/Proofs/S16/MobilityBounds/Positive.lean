module

public import Phi44Eps.Statements.S16.Mobility
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Mixture
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Windows.Heat

/-!
# Lemma 16.1(ii): `K_r^{1/2} f ≤ C K_r^{1/2} Σ_R f` for `f ≥ 0`

Paper `paper/phi44eps.tex`, lines 6050 and 6068–6072. The part `t ≤ 2s₀` of the mixture and the comparison of the heat kernels at the times `r²/2` and `r²/2 + t² ≤ 9r²/2`.
-/

public section

open Finset
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace MobilityBounds

/-- The comparison of the heat kernels with a positive constant. -/
theorem exists_heat_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a a' : ℝ), 1 / 2 ≤ a → a ≤ a' → a' ≤ 9 * a → ∀ x, torusHeatKernel N a x ≤ C * torusHeatKernel N a' x := by
  obtain ⟨C, h⟩ := heatKernelComparison
  refine ⟨|C| + 1, by positivity, fun N _ a a' h1 h2 h3 x => (h N a a' h1 h2 h3 x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (Kernels.torusHeatKernel_nonneg N (by linarith) x)

variable {M : ObsModel}

/-- The entries of `Σ_R` do not decrease in `R`. -/
private theorem mobility_apply_mono (hM : M.IsAdmissible) {r : ℝ} {R : ℝ≥0∞} (hr : 0 < r) (hR : .ofReal r ≤ R) (x y : TorusSite M.N) :
    M.mobility (.ofReal r) x y ≤ M.mobility R x y := by
  rcases hR.eq_or_lt with h | h
  · rw [h]
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (ObsLaws.θ_pos hM).le)
    have h1 : M.window M.s₀ R = M.window M.s₀ (.ofReal r) + M.window r R := Chain.window_add M.ε M.s₀ hr R
    rw [h1, Matrix.add_apply]
    exact le_add_of_nonneg_right (ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hr h x y)

/-- `K_r^{1/2} ≤ 2C K_r^{1/2} Σ_R` for the entries. -/
private theorem smooth_apply_le {C : ℝ} (hC : 0 < C)
    (hheat : ∀ (N : ℕ) [NeZero N] (a a' : ℝ), 1 / 2 ≤ a → a ≤ a' → a' ≤ 9 * a → ∀ x, torusHeatKernel N a x ≤ C * torusHeatKernel N a' x)
    (hM : M.IsAdmissible) (h1 : 1 ≤ M.s₀) {R : ℝ≥0∞} {r : ℝ} (hR : .ofReal (2 * M.s₀) ≤ R) (hr : M.s₀ ≤ r) (x y : TorusSite M.N) :
    M.smooth r x y ≤ 2 * C * (M.smooth r * M.mobility R) x y := by
  have h0 := hM.s₀_pos
  have hθ := ObsLaws.θ_pos hM
  have hconv := (isConv_heat (N := M.N) (r ^ 2 / 2)).mul (isConv_mobility M R)
  rw [← heat_half, isConv_heat (r ^ 2 / 2) x y, hconv x y]
  set z := x - y
  set p := torusHeatKernel M.N (r ^ 2 / 2) with hp
  have hp0 (z : TorusSite M.N) : 0 ≤ p z := Kernels.torusHeatKernel_nonneg _ (by positivity) z
  have h2 := sum_mul_window_le (N := M.N) hM.ε_nonneg hM.ε_le h0 (show M.s₀ ≤ 2 * M.s₀ by linarith) (fun w => -p (z - w)) (A := -(C⁻¹ * p z)) (B := 0) le_rfl
    fun t ht ht2 => by
      have h3 : ∑ w, -p (z - w) * torusHeatKernel M.N t w = -torusHeatKernel M.N (r ^ 2 / 2 + t) z := by
        rw [add_comm, ← Kernels.torusHeatKernel_mul, ← sum_neg_distrib]
        exact sum_congr rfl fun w _ => by ring
      have h4 := hheat M.N (r ^ 2 / 2) (r ^ 2 / 2 + t) (by nlinarith) (by nlinarith) (by nlinarith) z
      rw [h3, zero_mul, add_zero, neg_le_neg_iff, inv_mul_le_iff₀ hC]
      exact h4
  have hd : M.d (2 * M.s₀) ≤ 1 / 2 * M.θ := by
    rw [Mobility.d_eq h0 (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ hθ.le
    have h5 : M.s₀ / (2 * M.s₀) = 1 / 2 := by field_simp
    have hα : 1 ≤ M.α := by
      change 1 ≤ (3 + M.ε) / 2
      linarith [hM.ε_nonneg]
    rw [h5]
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα).trans (by rw [Real.rpow_one])
  have h6 : C⁻¹ * p z * (1 / 2 * M.θ) ≤ ∑ w, p (z - w) * torusWindowKernel M.N M.ε M.s₀ (.ofReal (2 * M.s₀)) w := by
    simp only [neg_mul, sum_neg_distrib, mul_zero, zero_mul, add_zero, neg_le_neg_iff] at h2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.2 hC.le) (hp0 z))) h2
    change _ ≤ M.θ - M.d (2 * M.s₀)
    linarith
  have h7 : M.θ⁻¹ * ∑ w, p (z - w) * torusWindowKernel M.N M.ε M.s₀ (.ofReal (2 * M.s₀)) w ≤ (heat M.N (r ^ 2 / 2) * M.mobility R) z 0 := by
    rw [Matrix.mul_apply, mul_sum]
    refine sum_le_sum fun w _ => ?_
    have h8 := mul_le_mul_of_nonneg_left (mobility_apply_mono hM (by linarith) hR w 0) (hp0 (z - w))
    rw [mobility_apply_zero] at h8
    refine le_trans (le_of_eq ?_) h8
    ring
  rw [heat_apply_zero]
  calc p z = 2 * C * (M.θ⁻¹ * (C⁻¹ * p z * (1 / 2 * M.θ))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hθ.le)).trans h7) (by positivity)

end MobilityBounds

open MobilityBounds

/-- **Lemma 16.1(ii)** (`Phi44Eps.ObsMobility.partPositive.Stmt`, line 6050). -/
theorem obsMobilityPositive : Phi44Eps.ObsMobility.partPositive.Stmt := by
  obtain ⟨C, hC, hheat⟩ := exists_heat_le
  refine forObsSettings_of obsHeatDecay obsHeatDecay fun _ _ _ _ _ _ _ => ⟨2 * C, by positivity, fun M _ _ hM hs2 _ _ _ R r f hR hr hf x => ?_⟩
  rw [Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (smooth_apply_le hC hheat hM (by linarith) hR hr x y) (hf y)

end Phi44Eps.Proofs
