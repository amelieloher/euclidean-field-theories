module

public import Phi44Eps.Defs.S16.Sizes
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Masses.Heat
import Phi44Eps.Proofs.S17.Sharp.Difference
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# Kernels of the range `ρ` acting on `e^{τΔ} f`, for `ρ² ≤ 2τ`

Paper `paper/phi44eps.tex`, lines 7248–7264. Let `F = e^{τΔ} f`. An even kernel acts on `F` as its mass up to `τ⁻¹` times its second moment (`exists_even_mulVec_le`). For `f ≥ 0` the numbers `sup_y e_ρ(x-y)^{1/4} F(y)` have an
`ℓ²` norm of at most `C|f|` (`exists_sup_le`). The second moments of the kernels that are used are in `sum_decayWeight_sq_le` and `sum_heat_sq_le`.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.Sharp

variable {N : ℕ} [NeZero N]

/-- **An even kernel acts on `e^{τΔ} f` as its mass** (line 7258), in `ℓ²`. -/
theorem exists_even_mulVec_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (τ : ℝ), 2 ≤ τ → τ ≤ 2 * (N : ℝ) ^ 2 → ∀ g : TorusField N, (∀ y, 0 ≤ g y) → (∀ y, g (-y) = g y) → ∀ f : TorusField N,
    √(sqNorm (Matrix.circulant g *ᵥ (Matrix.circulant (torusHeatKernel N τ) *ᵥ f) - (∑ y, g y) • (Matrix.circulant (torusHeatKernel N τ) *ᵥ f))) ≤ C / τ * (∑ y, g y * torusNorm y ^ 2) * √(sqNorm f) := by
  obtain ⟨C, hC, H⟩ := exists_even_kernel_le
  refine ⟨C, hC, fun N _ τ h1 h2 g hg heven f => ?_⟩
  have h3 := H N τ h1 h2 g hg heven
  set L := C / τ * ∑ y, g y * torusNorm y ^ 2 with hL
  have hL0 : 0 ≤ L := (sum_nonneg fun _ _ => abs_nonneg _).trans h3
  set K : TorusField N := fun x => ∑ y, g y * torusHeatKernel N τ (x - y) - (∑ y, g y) * torusHeatKernel N τ x with hK
  have e : Matrix.circulant g *ᵥ (Matrix.circulant (torusHeatKernel N τ) *ᵥ f) - (∑ y, g y) • (Matrix.circulant (torusHeatKernel N τ) *ᵥ f) = Matrix.circulant K *ᵥ f := by
    rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec]
    congr 1
    ext x z
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.circulant_apply, Matrix.circulant_apply, hK, ← Equiv.sum_comp (Equiv.subLeft x)]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [Matrix.circulant_apply, Matrix.circulant_apply, Equiv.subLeft_apply, sub_sub_cancel, sub_right_comm]
  rw [e, ← Real.sqrt_sq hL0, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt (sqNorm_mulVec_le hL0 (fun x => ?_) (fun y => ?_) f)
  · exact (Equiv.sum_comp (Equiv.subLeft x) fun w => |K w|).trans_le h3
  · exact (Equiv.sum_comp (Equiv.subRight y) fun w => |K w|).trans_le h3

private theorem sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * Real.exp x := by
  have := Real.quadratic_le_exp_of_nonneg hx
  linarith

/-- The second moment of `e_ρ`. -/
theorem sum_decayWeight_sq_le {c ρ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hρ : 1 ≤ ρ) : ∑ y : TorusSite N, decayWeight c ρ y * torusNorm y ^ 2 ≤ 8 / c ^ 2 * (512 * (12 / c) ^ 3) * ρ ^ 5 := by
  have hρ0 : 0 < ρ := by linarith
  have h := Dependence.sum_decayWeight_le (N := N) (half_pos hc) (by linarith) hρ 0
  have h1 (y : TorusSite N) : decayWeight c ρ y * torusNorm y ^ 2 ≤ 8 / c ^ 2 * ρ ^ 2 * decayWeight (c / 2) ρ y := by
    have h2 := sq_le_exp (x := c / 2 * torusNorm y / ρ) (div_nonneg (mul_nonneg (by linarith) (FiniteSet.torusNorm_nonneg y)) hρ0.le)
    have e1 : decayWeight c ρ y = decayWeight (c / 2) ρ y * (Real.exp (c / 2 * torusNorm y / ρ))⁻¹ := by
      rw [decayWeight, decayWeight, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    have e2 : torusNorm y ^ 2 = 4 / c ^ 2 * ρ ^ 2 * (c / 2 * torusNorm y / ρ) ^ 2 := by field_simp; norm_num
    rw [e1, e2]
    have h3 := Dependence.decayWeight_pos (c / 2) ρ y
    have h4 := Real.exp_pos (c / 2 * torusNorm y / ρ)
    calc _ ≤ decayWeight (c / 2) ρ y * (Real.exp (c / 2 * torusNorm y / ρ))⁻¹ * (4 / c ^ 2 * ρ ^ 2 * (2 * Real.exp (c / 2 * torusNorm y / ρ))) := by gcongr
      _ = _ := by field_simp; ring
  refine (sum_le_sum fun y _ => h1 y).trans ?_
  rw [← mul_sum]
  have h5 : ∑ y : TorusSite N, decayWeight (c / 2) ρ y ≤ 512 * (6 / (c / 2)) ^ 3 * ρ ^ 3 := by
    simpa only [zero_sub, Dependence.decayWeight_neg] using h
  calc _ ≤ 8 / c ^ 2 * ρ ^ 2 * (512 * (6 / (c / 2)) ^ 3 * ρ ^ 3) := by gcongr
    _ = _ := by rw [show 6 / (c / 2) = 12 / c by ring]; ring

/-- The second moment of `e^{ρ²Δ}`. -/
theorem sum_heat_sq_le (N : ℕ) [NeZero N] {ρ : ℝ} (hρ : 1 ≤ ρ) : ∑ y : TorusSite N, torusHeatKernel N (ρ ^ 2) y * torusNorm y ^ 2 ≤ 2 * TestVector.heatConst * ρ ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  have h := TestVector.sum_exp_mul_heat_le N hρ (sq_nonneg ρ) le_rfl
  calc _ ≤ ∑ y : TorusSite N, 2 * ρ ^ 2 * (Real.exp (torusNorm y / ρ) * torusHeatKernel N (ρ ^ 2) y) := sum_le_sum fun y _ => by
        have h2 := sq_le_exp (x := torusNorm y / ρ) (div_nonneg (FiniteSet.torusNorm_nonneg y) hρ0.le)
        have e2 : torusNorm y ^ 2 = ρ ^ 2 * (torusNorm y / ρ) ^ 2 := by field_simp
        have h3 := Kernels.torusHeatKernel_nonneg N (sq_nonneg ρ) y
        rw [e2]
        calc _ ≤ torusHeatKernel N (ρ ^ 2) y * (ρ ^ 2 * (2 * Real.exp (torusNorm y / ρ))) := by gcongr
          _ = _ := by ring
    _ = 2 * ρ ^ 2 * ∑ y : TorusSite N, Real.exp (torusNorm y / ρ) * torusHeatKernel N (ρ ^ 2) y := (mul_sum _ _ _).symm
    _ ≤ 2 * ρ ^ 2 * TestVector.heatConst := by gcongr
    _ = _ := by ring

/-- **The largest value of `F = e^{τΔ} f` near `x`** (line 7249), for `f ≥ 0` and `σ² = 2τ`, `ρ ≤ σ`. -/
theorem exists_sup_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (c ρ σ : ℝ), 0 < c → c ≤ 1 → 1 ≤ ρ → ρ ≤ σ → 2 ≤ σ → σ ≤ N → ∀ f : TorusField N, 0 ≤ f →
    ∃ B : TorusField N, 0 ≤ B ∧ (∀ x y, (Matrix.circulant (torusHeatKernel N (σ ^ 2 / 2)) *ᵥ f) y ≤ decayWeight c ρ (x - y) ^ (-(1 / 4) : ℝ) * B x) ∧ √(sqNorm B) ≤ C / c ^ 3 * √(sqNorm f) := by
  obtain ⟨C, hC, H⟩ := ObsMasses.exists_torusHeat_decay
  refine ⟨C * 7077888, by positivity, fun N _ c ρ σ hc hc1 hρ hρσ hσ hσN f hf => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσ3 : 0 < σ ^ (-3 : ℝ) := Real.rpow_pos_of_pos hσ0 _
  let A : Matrix (TorusSite N) (TorusSite N) ℝ := fun x z => C * σ ^ (-3 : ℝ) * decayWeight (c / 4) σ (x - z)
  have hA (x z : TorusSite N) : 0 ≤ A x z := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hrow (x : TorusSite N) : ∑ z, |A x z| ≤ C * 7077888 / c ^ 3 := by
    simp only [abs_of_nonneg (hA _ _), A]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Dependence.sum_decayWeight_le (by linarith : 0 < c / 4) (by linarith) (by linarith : 1 ≤ σ) x) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hσ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
    norm_num
  have hcol (z : TorusSite N) : ∑ x, |A x z| ≤ C * 7077888 / c ^ 3 := by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (hrow z)
    simp only [A]
    rw [← neg_sub, Dependence.decayWeight_neg]
  have hL : 0 ≤ C * 7077888 / c ^ 3 := by positivity
  refine ⟨A *ᵥ f, fun x => sum_nonneg fun z _ => mul_nonneg (hA x z) (hf z), fun x y => ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hf z)
    have hw := Dependence.decayWeight_pos c ρ (x - y)
    have h1 := H N σ (σ ^ 2 / 2) hσ hσN le_rfl (by nlinarith) (y - z)
    rw [Matrix.circulant_apply]
    have h2 : Real.exp (-(torusNorm (y - z) / (2 * σ))) ≤ decayWeight c ρ (x - y) ^ (-(1 / 4) : ℝ) * decayWeight (c / 4) σ (x - z) := by
      rw [Dependence.decayWeight_rpow, decayWeight, decayWeight, ← Real.exp_add, Real.exp_le_exp]
      have h3 := FiniteSet.torusNorm_add_le (x - y) (y - z)
      rw [sub_add_sub_cancel] at h3
      have h4 := FiniteSet.torusNorm_nonneg (x - y)
      have h5 := FiniteSet.torusNorm_nonneg (y - z)
      have h6 : torusNorm (x - y) / σ ≤ torusNorm (x - y) / ρ := div_le_div_of_nonneg_left h4 hρ0 hρσ
      have h7 : torusNorm (x - z) / σ ≤ torusNorm (x - y) / σ + torusNorm (y - z) / σ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right h3 hσ0.le
      have h8 : 0 ≤ torusNorm (y - z) / σ := div_nonneg h5 hσ0.le
      have e1 : -(torusNorm (y - z) / (2 * σ)) = -(1 / 2) * (torusNorm (y - z) / σ) := by field_simp
      have e2 : -(c * -(1 / 4) * torusNorm (x - y) / ρ) + -(c / 4 * torusNorm (x - z) / σ) = c / 4 * (torusNorm (x - y) / ρ - torusNorm (x - z) / σ) := by ring
      rw [e1, e2]
      nlinarith
    calc _ ≤ C * σ ^ (-3 : ℝ) * Real.exp (-(torusNorm (y - z) / (2 * σ))) := h1
      _ ≤ C * σ ^ (-3 : ℝ) * (decayWeight c ρ (x - y) ^ (-(1 / 4) : ℝ) * decayWeight (c / 4) σ (x - z)) := by gcongr
      _ = _ := by simp only [A]; ring
  · rw [← Real.sqrt_sq hL, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (sqNorm_mulVec_le hL hrow hcol f)

end Phi44Eps.Proofs.Sharp
