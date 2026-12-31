module

public import SigmaModel.Statements.Spin.VarianceSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Upper range of the spin variance sum
SpinVarianceAbove, L3774–L3783.
-/

public section

namespace SigmaModel

private theorem ceil_log_div_sqrt {K B : ℝ} (hK : 0 < K) (hB : 1 ≤ B) :
    (⌈K * Real.log B⌉₊ : ℝ) * (Real.sqrt B)⁻¹ ≤ 2 * K + 1 := by
  have hlog := Real.log_nonneg hB
  have hs : 1 ≤ Real.sqrt B := by simpa using Real.sqrt_le_sqrt hB
  have hc := Nat.ceil_lt_add_one (mul_nonneg hK.le hlog)
  have hl := Real.log_le_rpow_div (ε := 1 / 2) (show 0 ≤ B by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at hl
  have hp : (0 : ℝ) < Real.sqrt B := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hl hK.le]

theorem SpinVarianceAbove.proof : SpinVarianceAbove.Stmt := by
  intro ρ K hρ hρ1 hK
  have hn : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hρ] using hρ1
  have hn2 : ‖ρ ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)
  have hg : Summable (fun h : ℕ => ρ ^ h) := summable_geometric_of_norm_lt_one hn
  have hg2 : Summable (fun h : ℕ => (ρ ^ 2) ^ h) :=
    summable_geometric_of_norm_lt_one hn2
  have hh : Summable (fun h : ℕ => (h : ℝ) * (ρ ^ 2) ^ h) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn2
  let f (h : ℕ) := ρ ^ h + (1 + (h : ℝ)) * ρ ^ (2 * h)
  have hf : ∀ h, 0 ≤ f h := fun h => by dsimp [f]; positivity
  have hfs : Summable f := by
    simpa only [f, pow_mul, add_mul, one_mul, add_assoc] using hg.add (hg2.add hh)
  refine ⟨K * ((∑' h, f h) + (2 * K + 1)), by
    have hsum : 0 ≤ ∑' h, f h := tsum_nonneg hf
    exact mul_pos hK (by linarith), ?_⟩
  intro B A hB hA m hm err he
  have hcoef : 0 ≤ K * A ^ 2 / B ^ 2 := by positivity
  have hm' : (m : ℝ) * (Real.sqrt B)⁻¹ ≤ 2 * K + 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)).trans
      (ceil_log_div_sqrt hK hB)
  calc
    |∑ h ∈ Finset.range m, err h| ≤ ∑ h ∈ Finset.range m, |err h| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Finset.range m, K * A ^ 2 / B ^ 2 * (f h + (Real.sqrt B)⁻¹) := by
      apply Finset.sum_le_sum
      intro h hh
      simpa only [f, add_right_comm] using he h (Finset.mem_range.mp hh)
    _ = K * A ^ 2 / B ^ 2 * ((∑ h ∈ Finset.range m, f h) +
        (m : ℝ) * (Real.sqrt B)⁻¹) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp
    _ ≤ K * A ^ 2 / B ^ 2 * ((∑' h, f h) + (2 * K + 1)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hfs.sum_le_tsum _ (fun h _ => hf h)) hm') hcoef
    _ = _ := by ring

end SigmaModel
