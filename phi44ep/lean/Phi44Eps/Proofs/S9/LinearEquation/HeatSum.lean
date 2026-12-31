module

public import Phi44Eps.Proofs.S9.LinearEquation.HeatJets
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Sums of heat kernels

A sum `∑_y J(y) k(z - p_y)` of heat kernels with a summable `J` is twice differentiable, and its derivatives are the sums of the derivatives (`heat_sum`). Used for the direction `Q_r ∂^{|I|+1}W̄`, paper `paper/phi44eps.tex`, line 3270.
-/

public section

namespace Phi44Eps.Proofs.LinearEq

section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : E → ℝ} {C : ℝ} {J : ι → ℝ} {p : ι → E}

private def term (k : E → ℝ) (J : ι → ℝ) (p : ι → E) (y : ι) (z : E) : ℝ := J y • k (z - p y)

private theorem term_contDiff (hk : ContDiff ℝ 2 k) (y : ι) : ContDiff ℝ 2 (term k J p y) := by
  have h : ContDiff ℝ 2 (J y • fun z => k (z - p y)) := (hk.comp (contDiff_id.sub contDiff_const)).const_smul (J y)
  exact h

private theorem term_deriv (hk : ContDiff ℝ 2 k) {m : ℕ} (hm : m ≤ 2) (y : ι) (z : E) : iteratedFDeriv ℝ m (term k J p y) z = J y • iteratedFDeriv ℝ m k (z - p y) := by
  have h1 : ContDiffAt ℝ m (fun z => k (z - p y)) z := ((hk.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast hm)).contDiffAt
  have h2 := iteratedFDeriv_const_smul_apply' (a := J y) h1
  rwa [iteratedFDeriv_comp_sub] at h2

private theorem term_bound (hk : ContDiff ℝ 2 k) (hC : ∀ m ≤ 2, ∀ x, ‖iteratedFDeriv ℝ m k x‖ ≤ C) {m : ℕ} (hm : m ≤ 2) (y : ι) (z : E) : ‖iteratedFDeriv ℝ m (term k J p y) z‖ ≤ |J y| * C := by
  rw [term_deriv hk hm, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC m hm _) (abs_nonneg _)

private theorem le_two {m : ℕ} (hm : (m : ℕ∞) ≤ (2 : ℕ∞)) : m ≤ 2 := by exact_mod_cast hm

private theorem kernel_contDiff (hk : ContDiff ℝ 2 k) (hC : ∀ m ≤ 2, ∀ x, ‖iteratedFDeriv ℝ m k x‖ ≤ C) (hJ : Summable J) : ContDiff ℝ 2 (fun z => ∑' y, term k J p y z) :=
  contDiff_tsum (𝕜 := ℝ) (N := (2 : ℕ∞)) (term_contDiff hk) (v := fun _ y => |J y| * C) (fun _ _ => hJ.abs.mul_right C) fun _ y z hm => term_bound hk hC (le_two hm) y z

private theorem kernel_deriv (hk : ContDiff ℝ 2 k) (hC : ∀ m ≤ 2, ∀ x, ‖iteratedFDeriv ℝ m k x‖ ≤ C) (hJ : Summable J) {m : ℕ} (hm : m ≤ 2) (z : E) (e : Fin m → E) :
    iteratedFDeriv ℝ m (fun z => ∑' y, term k J p y z) z e = ∑' y, J y * iteratedFDeriv ℝ m k (z - p y) e := by
  have h1 := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := (2 : ℕ∞)) (term_contDiff hk) (v := fun _ y => |J y| * C) (fun _ _ => hJ.abs.mul_right C) (fun _ y z hm => term_bound (p := p) hk hC (le_two hm) y z) (k := m)
    (by exact_mod_cast hm) z
  have h2 : Summable fun y => iteratedFDeriv ℝ m (term k J p y) z := Summable.of_norm_bounded (hJ.abs.mul_right C) fun y => term_bound hk hC hm y z
  rw [h1, ContinuousMultilinearMap.tsum_eval h2]
  refine tsum_congr fun y => ?_
  rw [term_deriv hk hm, smul_apply, smul_eq_mul]

end

theorem heat_sum {J : Site → ℝ} (hJ : Summable J) (p : Site → Space) {C : ℝ} (hC : ∀ (z : Space) (k : ℕ), k ≤ 4 → ‖iteratedFDeriv ℝ k (spaceHeatKernel 1) z‖ ≤ C * Real.exp (-‖z‖)) :
    ContDiff ℝ 2 (fun z => ∑' y, J y * spaceHeatKernel 1 (z - p y)) ∧
    ∀ m ≤ 2, ∀ z (e : Fin m → Space), iteratedFDeriv ℝ m (fun z => ∑' y, J y * spaceHeatKernel 1 (z - p y)) z e = ∑' y, J y * heatRow z e (p y) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0 (by norm_num))
  have hb (m : ℕ) (hm : m ≤ 2) (x : Space) : ‖iteratedFDeriv ℝ m (spaceHeatKernel 1) x‖ ≤ C := (hC x m (by omega)).trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _))))
  exact ⟨kernel_contDiff (contDiff_heat_nat 2) hb hJ, fun m hm z e => kernel_deriv (contDiff_heat_nat 2) hb hJ hm z e⟩

end Phi44Eps.Proofs.LinearEq
