module

public import Phi44Eps.Defs.S1112.ContinuumKernels
import Phi44Eps.Proofs.S9.LinearEquation.HeatJets
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise

/-!
# The heat kernels of `ℤ³` and `ℝ³` at a length `M`

Paper `paper/phi44eps.tex`, lines 3167 and 3276–3281: the kernels `Q^{(i)}` and `Q` differ by a relative error of the order `M^{-2}`. Both heat kernels at the length `M ≥ 1` are at most `L M^{-3} e^{-|x|/M}` at the sites, and their difference is at most
`L M^{-5} e^{-|x|/M}` (`exists_kernel_size`). The sum of `e^{-c|x/M-p|}` over the sites is at most `C M³` (`exists_site_sum`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.LinearEq

/-- The heat kernel of `ℝ³` at the length `M`, at the sites. -/
@[expose] noncomputable def siteHeat (M : ℝ) (x : Site) : ℝ := spaceHeatKernel M (siteToSpace x)

/-- The weight `e^{-|x|/M}`. -/
@[expose] noncomputable def siteDecay (M : ℝ) (x : Site) : ℝ := Real.exp (-(siteNorm x / M))

theorem siteDecay_pos (M : ℝ) (x : Site) : 0 < siteDecay M x := Real.exp_pos _

theorem siteDecay_mono {m M : ℝ} (hm : 0 < m) (h : m ≤ M) (x : Site) : siteDecay m x ≤ siteDecay M x :=
  Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (norm_nonneg _) hm h))

theorem siteDecay_neg (M : ℝ) (x : Site) : siteDecay M (-x) = siteDecay M x := by
  have h : siteToSpace (-x) = -siteToSpace x := by
    ext i
    simp [siteToSpace]
  rw [siteDecay, siteDecay, siteNorm, siteNorm, h, norm_neg]

theorem exists_kernel_size : ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℝ, 1 ≤ M → ∀ x : Site, |smoothingKernel M x| ≤ L * M⁻¹ ^ 3 * siteDecay M x ∧ |siteHeat M x| ≤ L * M⁻¹ ^ 3 * siteDecay M x ∧
    |smoothingKernel M x - siteHeat M x| ≤ L * M⁻¹ ^ 5 * siteDecay M x := by
  obtain ⟨C, hC, h⟩ := LocalLimit.exists_scaled_pointwise
  obtain ⟨D, hD, h'⟩ := exists_heat_jets
  refine ⟨1 + C + D, by linarith, fun M hM x => ?_⟩
  have hM0 : 0 < M := by linarith
  have hw := siteDecay_pos M x
  have e : Real.exp (-‖scaledSite M x‖) = siteDecay M x := by rw [LocalLimit.norm_scaledSite hM0, siteDecay]
  have h1 := h M hM x
  have h2 : ‖iteratedFDeriv ℝ 0 (spaceHeatKernel 1) (scaledSite M x)‖ ≤ _ := h' (scaledSite M x) 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, e, ← LocalLimit.scale_spaceHeatKernel hM0] at h2
  rw [e, ← LocalLimit.scale_spaceHeatKernel hM0, ← mul_sub] at h1
  have hc : M⁻¹ ^ 3 * M ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hM0.ne', one_pow]
  have hi : 0 < M⁻¹ := inv_pos.2 hM0
  have hi1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hscale {a b : ℝ} (hab : |M ^ 3 * a| ≤ b) : |a| ≤ M⁻¹ ^ 3 * b := by
    calc |a| = M⁻¹ ^ 3 * |M ^ 3 * a| := by rw [abs_mul, abs_of_pos (pow_pos hM0 3), ← mul_assoc, hc, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hab (by positivity)
  have k1 := hscale h1
  have k2 := hscale h2
  change |siteHeat M x| ≤ _ at k2
  change |smoothingKernel M x - siteHeat M x| ≤ _ at k1
  have k3 : |smoothingKernel M x - siteHeat M x| ≤ C * M⁻¹ ^ 5 * siteDecay M x := k1.trans_eq (by ring)
  have h53 : M⁻¹ ^ 5 ≤ M⁻¹ ^ 3 := pow_le_pow_of_le_one hi.le hi1 (by norm_num)
  have k4 : |siteHeat M x| ≤ D * M⁻¹ ^ 3 * siteDecay M x := k2.trans_eq (by ring)
  have k5 : |smoothingKernel M x| ≤ |smoothingKernel M x - siteHeat M x| + |siteHeat M x| := by simpa using abs_add_le (smoothingKernel M x - siteHeat M x) (siteHeat M x)
  have k6 : C * M⁻¹ ^ 5 * siteDecay M x ≤ C * M⁻¹ ^ 3 * siteDecay M x := by gcongr
  have p3 : 0 ≤ M⁻¹ ^ 3 * siteDecay M x := by positivity
  have p5 : 0 ≤ M⁻¹ ^ 5 * siteDecay M x := by positivity
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [k3, k4, k5, k6, p3]
  · nlinarith only [k4, p3, mul_nonneg hC.le p3]
  · nlinarith only [k3, p5, mul_nonneg hD.le p5]

theorem exists_site_sum {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ (p : Space) (F : Finset Site), ∑ x ∈ F, Real.exp (-(c * ‖scaledSite M x - p‖)) ≤ C * M ^ 3 := by
  classical
  obtain ⟨C, hC, h⟩ := Derivatives.exists_cell_sum hc
  refine ⟨27 * Real.exp c * C, by positivity, fun M hM p F => ?_⟩
  have hM0 : 0 < M := by linarith
  have h1 (x : Site) : Real.exp (-(c * ‖scaledSite M x - p‖)) ≤ Real.exp c * Real.exp (-(c * ‖Derivatives.cellPoint M (Derivatives.cell M x) - M • p‖ / M)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := Derivatives.norm_sub_cellPoint_le hM0 x
    have h3 : ‖siteToSpace x - M • p‖ = M * ‖scaledSite M x - p‖ := by
      have : siteToSpace x - M • p = M • (scaledSite M x - p) := by rw [scaledSite, smul_sub, smul_inv_smul₀ hM0.ne']
      rw [this, norm_smul, Real.norm_of_nonneg hM0.le]
    have h4 : ‖Derivatives.cellPoint M (Derivatives.cell M x) - M • p‖ ≤ M + M * ‖scaledSite M x - p‖ := by
      rw [← h3]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (siteToSpace x) _).trans (add_le_add ?_ le_rfl)
      rwa [norm_sub_rev]
    have h5 : ‖Derivatives.cellPoint M (Derivatives.cell M x) - M • p‖ / M ≤ 1 + ‖scaledSite M x - p‖ := by
      rw [div_le_iff₀ hM0]
      linarith
    rw [mul_div_assoc]
    nlinarith
  calc _ ≤ ∑ x ∈ F, Real.exp c * Real.exp (-(c * ‖Derivatives.cellPoint M (Derivatives.cell M x) - M • p‖ / M)) := sum_le_sum fun x _ => h1 x
    _ = ∑ m ∈ F.image (Derivatives.cell M), ∑ x ∈ F with Derivatives.cell M x = m, Real.exp c * Real.exp (-(c * ‖Derivatives.cellPoint M (Derivatives.cell M x) - M • p‖ / M)) :=
        (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem _ hx) _).symm
    _ ≤ ∑ m ∈ F.image (Derivatives.cell M), 27 * M ^ 3 * (Real.exp c * Real.exp (-(c * ‖Derivatives.cellPoint M m - M • p‖ / M))) := by
        refine sum_le_sum fun m _ => ?_
        rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Derivatives.card_le_of_ball hM (Derivatives.cellPoint M m) _ fun z hz => ?_) (by positivity)
        rw [← (mem_filter.1 hz).2]
        exact Derivatives.norm_sub_cellPoint_le hM0 z
    _ = 27 * M ^ 3 * Real.exp c * ∑ m ∈ F.image (Derivatives.cell M), Real.exp (-(c * ‖Derivatives.cellPoint M m - M • p‖ / M)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ 27 * M ^ 3 * Real.exp c * C := mul_le_mul_of_nonneg_left (h M hM0 _ _) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.LinearEq
