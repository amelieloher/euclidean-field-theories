module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Cost.Budget.SeriesTools
public import Mathlib.Analysis.PSeries

/-! Scale factors in CostLabelTwoCopy, L4899–L4911. -/

public section

namespace SigmaModel.CostLabelTwo

theorem scaleRatio {n L k : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β : ℝ} {B : ℕ → ℝ} (hβ : 0 < β) (hk : 1 ≤ B k)
    (hB : ∀ l ≤ k, IsRemaining n β ((L : ℝ) ^ l) (B l))
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ l ≤ k, B l / β * B l ^ c ≤
      ((1 + 2 * stiffGamma n L) ^ (1 + c) * (1 + (k - l : ℕ) : ℝ) ^ (1 + c)) *
        (B k / β * B k ^ c) := by
  intro l hl
  have hle := SpinPredictionBounds.remaining_anti hn hL (hB l hl) (hB k le_rfl) hl
  have hs := (SpinPredictionBounds.remaining_spacing hn hL (hB l hl)
    (hB k le_rfl) hl hk).2
  have hγ := (SpinPredictionBounds.gamma_pos hn hL).le
  have hq : B l / B k ≤ (1 + 2 * stiffGamma n L) * (1 + (k - l : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < B k)).2
    have h1 : B l ≤ B k + 2 * stiffGamma n L * (k - l : ℕ) := by linarith
    calc
      B l ≤ B k + 2 * stiffGamma n L * (k - l : ℕ) := h1
      _ ≤ B k * ((1 + 2 * stiffGamma n L) * (1 + (k - l : ℕ) : ℝ)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk)
          (mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (k - l)))]
      _ = _ := by ring
  have hk' : 0 < B k := by positivity
  have hl' : 0 < B l := hk'.trans_le hle
  have hh : (B l / B k) ^ (1 + c) ≤
      (1 + 2 * stiffGamma n L) ^ (1 + c) * (1 + (k - l : ℕ) : ℝ) ^ (1 + c) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hq (by positivity)
  calc
    _ = (B l / B k) ^ (1 + c) * (B k / β * B k ^ c) := by
      rw [Real.rpow_add (div_pos hl' hk'), Real.rpow_one,
        Real.div_rpow hl'.le hk'.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

/-- Uniform bounds on the geometric outer sum and the inverse-power inner sum. -/
theorem scaleSums (L : ℕ) (hL : 2 ≤ L) (c : ℝ) (hc : 0 ≤ c) :
    ∃ G T : ℝ, 0 ≤ G ∧ 0 ≤ T ∧
      (∀ k, (∑ i ∈ Finset.range (k + 1),
        (L : ℝ)⁻¹ ^ (k - i) * (1 + (k - i : ℕ) : ℝ) ^ (1 + c)) ≤ G) ∧
      (∀ k i, i ≤ k → (∑ l ∈ Finset.range i,
        (1 + (k - l : ℕ) : ℝ) ^ (-3 : ℝ)) ≤ T) ∧
      (∀ k : ℕ, (L : ℝ)⁻¹ ^ k * (1 + (k : ℝ)) ^ (1 + c) ≤ G) ∧
      (∀ k, (∑ i ∈ Finset.range (k + 1), (L : ℝ)⁻¹ ^ (k - i)) ≤ G) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  let f (j : ℕ) := (L : ℝ)⁻¹ ^ j * (1 + (j : ℝ)) ^ (1 + c)
  let g (j : ℕ) := (1 + (j : ℝ)) ^ (-3 : ℝ)
  have hf : Summable f := by
    have h := CostBudget.summable_geometric_affine_rpow
      (ρ := (L : ℝ)⁻¹) (c := 1) (a := 1 + c)
      (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) zero_le_one (by positivity)
    exact h.of_nonneg_of_le (fun _ => by positivity) fun j => by
      dsimp [f]
      gcongr
      linarith
  have hg : Summable g := by
    have h := (Real.summable_nat_rpow (p := -3)).2 (by norm_num)
    simpa [g, Nat.cast_add, add_comm] using (summable_nat_add_iff 1).2 h
  have hf0 (j : ℕ) : 0 ≤ f j := by positivity
  have hg0 (j : ℕ) : 0 ≤ g j := by positivity
  have hsumF (k : ℕ) : (∑ i ∈ Finset.range (k + 1), f (k - i)) ≤ ∑' j, f j := by
    rw [show (∑ i ∈ Finset.range (k + 1), f (k - i)) =
        ∑ i ∈ Finset.range (k + 1), f i by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (k + 1)]
    exact hf.sum_le_tsum (Finset.range (k + 1)) (fun i _ => hf0 i)
  refine ⟨∑' j, f j, ∑' j, g j, tsum_nonneg hf0, tsum_nonneg hg0, hsumF, ?_, ?_, ?_⟩
  · intro k i hi
    calc
      _ ≤ ∑ l ∈ Finset.range (k + 1), g (k - l) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by omega)
        · intro j _ _
          exact hg0 _
      _ ≤ _ := by
        rw [show (∑ l ∈ Finset.range (k + 1), g (k - l)) =
            ∑ l ∈ Finset.range (k + 1), g l by
          simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect g (k + 1)]
        exact hg.sum_le_tsum (Finset.range (k + 1)) (fun j _ => hg0 j)
  · intro k
    exact (hf.le_tsum k (fun j _ => hf0 j))
  · intro k
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hsumF k)
    dsimp [f]
    apply le_mul_of_one_le_right (by positivity)
    exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (k - i)]) (by positivity)

end SigmaModel.CostLabelTwo
