module

public import SigmaModel.Proofs.Pin.Small.BackwardGrowth

/-! Backward iteration of the gradient and square recurrences, L4661–L4666,
L4679–L4682. -/

public section

namespace SigmaModel.PinGrowthProof

/-- Summing the contracting gradient recurrence bounds its total squared contribution. -/
theorem gradient_sum (k : ℕ) (D w H : ℕ → ℝ) (K : ℝ)
    (hD : ∀ i ≤ k, 0 ≤ D i) (hTop : D k ≤ 2)
    (hw : ∀ i < k, 0 ≤ w i)
    (hstep : ∀ i < k, D i ≤ D (i+1) / 2 + K * Real.sqrt (w i) * H (i+1)) :
    ∀ i ≤ k, (∑ l ∈ Finset.Ico i k, D (l+1)^2) ≤
      8 + 4*K^2 * ∑ l ∈ Finset.Ico i k, w l * H (l+1)^2 := by
  intro i hi
  have hsq (l : ℕ) (hl : l < k) :
      D l ^ 2 ≤ D (l+1)^2 / 2 + 2*K^2 * w l * H (l+1)^2 := by
    have h := hstep l hl
    have h' := pow_le_pow_left₀ (hD l hl.le) h 2
    have h'' : (D (l+1)/2 + K * Real.sqrt (w l) * H (l+1)) ^ 2 ≤
        D (l+1)^2/2 + 2*(K * Real.sqrt (w l) * H (l+1))^2 := by
      nlinarith only [sq_nonneg (D (l+1)/2 - K * Real.sqrt (w l) * H (l+1))]
    exact h'.trans (by simpa only [mul_pow, Real.sq_sqrt (hw l hl), mul_assoc] using h'')
  have hsum := Finset.sum_le_sum (s := Finset.Ico i k)
    (fun l hl => hsq l (Finset.mem_Ico.mp hl).2)
  simp only [mul_assoc] at hsum
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have ht : D k ^ 2 ≤ 4 := by nlinarith [hD k le_rfl]
  have telescope : ∀ m ≥ i, (∑ l ∈ Finset.Ico i m, D l ^ 2) + D m ^ 2 =
      (∑ l ∈ Finset.Ico i m, D (l+1)^2) + D i ^ 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
      linarith
  linarith [sq_nonneg (D i), telescope k hi]

/-- The maximal later field norms obey a scalar backward Gronwall bound. -/
theorem square_growth (k : ℕ) (D w H F : ℕ → ℝ) (K : ℝ)
    (hK : 1 ≤ K) (hD : ∀ i ≤ k, 0 ≤ D i) (hTop : D k ≤ 2)
    (hw : ∀ i < k, 0 ≤ w i) (hH : ∀ i ≤ k, 0 ≤ H i)
    (hstep : ∀ i < k, D i ≤ D (i+1) / 2 + K * Real.sqrt (w i) * H (i+1))
    (hF : ∀ i ≤ k, F i ^ 2 ≤ K + K * ∑ l ∈ Finset.Ico i k,
      (D (l+1)^2 + w l * H (l+1)^2))
    (hmax : ∀ i ≤ k, ∃ j, i ≤ j ∧ j ≤ k ∧ (H i ≤ 1 ∨ H i ≤ F j)) :
    ∀ i ≤ k, H i ^ 2 ≤ (10*K+4*K^3) *
      Real.exp ((10*K+4*K^3) * ∑ l ∈ Finset.Ico i k, w l) := by
  let C := 10*K+4*K^3
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ K ^ 3 by positivity]
  have hsum := gradient_sum k D w H K hD hTop hw hstep
  have hnon (l : ℕ) (hl : l ∈ Finset.Ico 0 k) :
      0 ≤ w l * H (l+1)^2 := mul_nonneg (hw l (Finset.mem_Ico.mp hl).2) (sq_nonneg _)
  have hrec (i : ℕ) (hi : i ≤ k) :
      H i ^ 2 ≤ C + C * ∑ l ∈ Finset.Ico i k, w l * H (l+1)^2 := by
    obtain ⟨j, hij, hj, hj'⟩ := hmax i hi
    have hpos : 0 ≤ ∑ l ∈ Finset.Ico i k, w l * H (l+1)^2 :=
      Finset.sum_nonneg fun l hl => hnon l (Finset.mem_Ico.mpr
        ⟨Nat.zero_le _, (Finset.mem_Ico.mp hl).2⟩)
    have hsumle : (∑ l ∈ Finset.Ico j k, w l * H (l+1)^2) ≤
        ∑ l ∈ Finset.Ico i k, w l * H (l+1)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Ico_subset_Ico_left hij
      · intro l hl _
        exact hnon l (Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hl).2⟩)
    rcases hj' with h | h
    · have hh := pow_le_pow_left₀ (hH i hi) h 2
      nlinarith
    · have hh := pow_le_pow_left₀ (hH i hi) h 2
      have hf := hF j hj
      rw [Finset.sum_add_distrib] at hf
      have hsum' := hsum j hj
      have hA : 0 ≤ 4*K^2 := by positivity
      have hB : 0 ≤ K := by linarith
      calc
        H i ^ 2 ≤ F j ^ 2 := hh
        _ ≤ K + K * (8 + 4*K^2 * (∑ l ∈ Finset.Ico i k, w l * H (l+1)^2) +
            ∑ l ∈ Finset.Ico i k, w l * H (l+1)^2) := by
          exact hf.trans (by gcongr; exact hsum'.trans (by gcongr))
        _ ≤ C + C * ∑ l ∈ Finset.Ico i k, w l * H (l+1)^2 := by
          dsimp [C]
          nlinarith [mul_nonneg hB hpos]
  exact PinBackwardGrowth.proof k w (fun i => H i ^ 2) C (by linarith)
    hw (fun _ _ => sq_nonneg _) hrec

end SigmaModel.PinGrowthProof
