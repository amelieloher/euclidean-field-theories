module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Tauto

/-! Positivity of an absolutely summable convolution at zero momentum, for L1011. -/

public section

open Filter Finset
open scoped Topology

namespace SigmaModel.ObsValid

private def interval (n : ℕ) : Finset ℤ := Ico 0 n

private noncomputable def overlap (n : ℕ) (z : ℤ) : ℝ :=
  ((interval n).filter fun x => x + z ∈ interval n).card / (n : ℝ)

private theorem interval_card (n : ℕ) : (interval n).card = n := by
  simp [interval, Int.card_Ico]

private theorem overlap_bounds (n : ℕ) (z : ℤ) :
    0 ≤ overlap n z ∧ overlap n z ≤ 1 := by
  refine ⟨by unfold overlap; positivity, ?_⟩
  by_cases hn : n = 0
  · simp [overlap, hn]
  have h := card_filter_le (s := interval n) (p := fun x => x + z ∈ interval n)
  rw [interval_card] at h
  exact (div_le_one (by positivity)).2 (by exact_mod_cast h)

private theorem overlap_limit (z : ℤ) :
    Tendsto (fun n => overlap n z) atTop (𝓝 1) := by
  have heq (n : ℕ) (hn : z.natAbs < n) :
      overlap n z = 1 - (z.natAbs : ℝ) / n := by
    have hfilter : (interval n).filter (fun x => x + z ∈ interval n) =
        Ico (max 0 (-z)) (min (n : ℤ) ((n : ℤ) - z)) := by
      ext x
      simp only [interval, mem_filter, mem_Ico, max_le_iff, lt_min_iff]
      omega
    have hc : ((interval n).filter fun x => x + z ∈ interval n).card = n - z.natAbs := by
      rw [hfilter, Int.card_Ico]
      omega
    unfold overlap
    rw [hc, Nat.cast_sub hn.le]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
  have h := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (z.natAbs : ℝ)
  have h' : Tendsto (fun n : ℕ => 1 - (z.natAbs : ℝ) / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop z.natAbs] with n hn
  exact (heq n hn).symm

/-- The integer square of side n based at zero. -/
@[expose] def latticeBox (n : ℕ) : Finset (ℤ × ℤ) := (Ico (0 : ℤ) n) ×ˢ (Ico (0 : ℤ) n)

private noncomputable def weight (n : ℕ) (z : ℤ × ℤ) : ℝ := overlap n z.1 * overlap n z.2

private theorem weight_count (n : ℕ) (z : ℤ × ℤ) :
    weight n z = ((latticeBox n).filter fun x => x + z ∈ latticeBox n).card / (n : ℝ)^2 := by
  have h : (latticeBox n).filter (fun x => x + z ∈ latticeBox n) =
      ((interval n).filter fun x => x + z.1 ∈ interval n) ×ˢ
        ((interval n).filter fun x => x + z.2 ∈ interval n) := by
    have hB : latticeBox n = interval n ×ˢ interval n := rfl
    rw [hB]
    ext x
    simp only [mem_filter, mem_product, Prod.fst_add, Prod.snd_add]
    tauto
  rw [h, card_product, Nat.cast_mul]
  unfold weight overlap
  ring

private theorem shifted_sum (B : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    ∑ y ∈ B, f (y - x) = ∑' z, if x + z ∈ B then f z else 0 := by
  classical
  let D := B.image (fun y => y - x)
  rw [tsum_eq_sum (s := D)]
  · rw [sum_image (fun a _ b _ h => sub_left_injective h)]
    apply sum_congr rfl
    intro y hy
    simp [add_comm x, hy]
  · intro z hz
    apply ite_eq_right
    intro h
    apply hz
    exact mem_image.mpr ⟨x + z, h, by abel⟩

private theorem weighted_sum (f : ℤ × ℤ → ℝ) (hf : Summable fun z => ‖f z‖) (n : ℕ) :
    (∑ x ∈ latticeBox n, ∑ y ∈ latticeBox n, f (y - x)) / (n : ℝ)^2 =
      ∑' z, weight n z * f z := by
  classical
  have hs (x : ℤ × ℤ) : Summable (fun z => if x + z ∈ latticeBox n then f z else 0) :=
    hf.of_norm_bounded fun z => by split_ifs <;> simp
  simp_rw [shifted_sum]
  rw [← Summable.tsum_finsetSum (fun x _ => hs x), div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro z
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, weight_count, div_eq_mul_inv]
  ring

/-- Absolute summability and nonnegative box quadratic forms imply nonnegative total mass. -/
theorem nonneg_tsum_of_box (f : ℤ × ℤ → ℝ) (hf : Summable fun z => ‖f z‖)
    (h : ∀ n, 0 ≤ ∑ x ∈ latticeBox n, ∑ y ∈ latticeBox n, f (y - x)) : 0 ≤ ∑' z, f z := by
  have hl : Tendsto (fun n => ∑' z, weight n z * f z) atTop (𝓝 (∑' z, f z)) := by
    apply tendsto_tsum_of_dominated_convergence hf
    · intro z
      have hw := (overlap_limit z.1).mul (overlap_limit z.2)
      simpa [weight] using hw.mul_const (f z)
    · refine Eventually.of_forall fun n z => ?_
      have h₁ := overlap_bounds n z.1
      have h₂ := overlap_bounds n z.2
      have hw : 0 ≤ weight n z ∧ weight n z ≤ 1 :=
        ⟨mul_nonneg h₁.1 h₂.1, (mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans (by simpa using h₂.2)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hw.2
  apply ge_of_tendsto hl
  exact Eventually.of_forall fun n => by
    rw [← weighted_sum f hf]
    exact div_nonneg (h n) (by positivity)

end SigmaModel.ObsValid
