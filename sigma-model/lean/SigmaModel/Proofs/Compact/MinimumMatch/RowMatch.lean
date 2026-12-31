module

public import SigmaModel.Proofs.Compact.MinimumMatch.PredictionEquation

/-!
# Comparing a decaying row on two matched finite patches, P2:L1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Finset

/-- A matched finite patch with pointwise close coefficients on an inner
ball gives a small readout error there. -/
theorem row_match {X X' E : Type*} [Fintype X] [Fintype X'] [DecidableEq X]
    [DecidableEq X'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset X) (P' : Finset X') (f : P ≃ P')
    (d : X → ℝ) (d' : X' → ℝ) {r a A B M e N : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hMass : ∑ y, Real.exp (-(a / 2) * d y) ≤ B)
    (hMass' : ∑ y, Real.exp (-(a / 2) * d' y) ≤ B)
    (K : X → ℝ) (K' : X' → ℝ)
    (hK : ∀ y, |K y| ≤ A * Real.exp (-a * d y))
    (hK' : ∀ y, |K' y| ≤ A * Real.exp (-a * d' y))
    (hP' : ∀ y, d' y ≤ r → y ∈ P')
    (hcard : ((univ.filter fun y : X => d y ≤ r).card : ℝ) ≤ N)
    (hdist : ∀ y : P, d' (f y) = d y)
    (hmatch : ∀ y : P, d y ≤ r → |K y - K' (f y)| ≤ e)
    (v : X' → E) (hv : ∀ y, ‖v y‖ ≤ M) :
    let w (y : X) : E := if hy : y ∈ P then v (f ⟨y, hy⟩) else 0
    ‖(∑ y, K y • w y) - ∑ y, K' y • v y‖ ≤
      e * M * N + 3 * A * M * B * Real.exp (-(a / 2) * r) := by
  classical
  let w (y : X) : E := if hy : y ∈ P then v (f ⟨y, hy⟩) else 0
  let w' (y : X') : E := if y ∈ P' then v y else 0
  let S := univ.filter (fun y : P => d y ≤ r)
  have hS : (S.card : ℝ) ≤ N := by
    apply le_trans _ hcard
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn Subtype.val
      (fun y hy => Finset.mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
      (fun x _ y _ h => Subtype.ext h)
  have hsum : (∑ y, K y • w y) = ∑ y : P, K y • v (f y) := by
    calc
      _ = ∑ y ∈ P, K y • w y := by
        symm
        apply sum_subset (subset_univ P)
        intro y _ hy
        simp [w, hy]
      _ = ∑ y : P, K y.val • w y.val := (Finset.sum_coe_sort P _).symm
      _ = _ := sum_congr rfl fun y _ => by simp [w, y.property]
  have hsum' : (∑ y, K' y • w' y) = ∑ y : P, K' (f y) • v (f y) := by
    calc
      _ = ∑ y ∈ P', K' y • w' y := by
        symm
        apply sum_subset (subset_univ P')
        intro y _ hy
        simp [w', hy]
      _ = ∑ y : P', K' y.val • w' y.val := (Finset.sum_coe_sort P' _).symm
      _ = ∑ y : P', K' y.val • v y.val := sum_congr rfl fun y _ => by simp [w', y.property]
      _ = _ := (Fintype.sum_equiv f (fun y : P => K' (f y) • v (f y))
        (fun y : P' => K' y • v y) (fun _ => rfl)).symm
  have hinner : ‖∑ y : P, (K y - K' (f y)) • v (f y)‖ ≤
      e * M * N + 2 * A * M * B * Real.exp (-(a / 2) * r) := by
    calc
      _ ≤ ∑ y : P, if d y ≤ r then e * M else
          2 * A * M * Real.exp (-a * d y) := by
        refine norm_sum_le_of_le _ fun y _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        split
        · exact mul_le_mul (hmatch y ‹_›) (hv _) (norm_nonneg _) he
        · have h : |K y - K' (f y)| ≤ 2 * A * Real.exp (-a * d y) := by
            calc
              _ ≤ |K y| + |K' (f y)| := by simpa [sub_eq_add_neg] using abs_add_le (K y) (-K' (f y))
              _ ≤ _ := by
                have h := hK' (f y)
                rw [hdist y] at h
                linarith [hK y]
          calc
            _ ≤ (2 * A * Real.exp (-a * d y)) * M :=
              mul_le_mul h (hv _) (norm_nonneg _) (by positivity)
            _ = _ := by ring
      _ ≤ ∑ y : P, ((if d y ≤ r then e * M else 0) +
          (2 * A * M * Real.exp (-(a / 2) * r)) * Real.exp (-(a / 2) * d y)) := by
        refine sum_le_sum fun y _ => ?_
        by_cases hy : d y ≤ r
        · simp [hy]
          positivity
        · simp only [ite_eq_right hy, zero_add]
          rw [mul_assoc (2 * A * M), ← Real.exp_add]
          calc
            _ = (2 * A * M) * Real.exp (-a * d y) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
              (by positivity)
      _ ≤ _ := by
        rw [sum_add_distrib, ← Finset.mul_sum]
        have hSsum : (∑ y : P, if d y ≤ r then e * M else 0) ≤ e * M * N := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          calc
            _ ≤ N * (e * M) := mul_le_mul_of_nonneg_right hS (by positivity)
            _ = _ := by ring
        have htail : ∑ y : P, Real.exp (-(a / 2) * d y) ≤ B := by
          rw [Finset.sum_coe_sort P (fun y : X => Real.exp (-(a / 2) * d y))]
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun _ _ _ => by positivity)).trans hMass
        exact (add_le_add hSsum (mul_le_mul_of_nonneg_left htail (by positivity))).trans_eq
          (by ring)
  have htail := local_row_difference d' a A B M r ha hA hM hMass' K' hK' v w'
    (fun y => by
      dsimp only [w']
      split
      · simpa
      · simpa using hv y)
    (fun y hy => by simp [w', hP' y hy])
  dsimp only
  change ‖(∑ y, K y • w y) - ∑ y, K' y • v y‖ ≤ _
  calc
    _ ≤ ‖(∑ y, K y • w y) - ∑ y, K' y • w' y‖ +
          ‖(∑ y, K' y • w' y) - ∑ y, K' y • v y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      have hi : ‖(∑ y, K y • w y) - ∑ y, K' y • w' y‖ ≤
          e * M * N + 2 * A * M * B * Real.exp (-(a / 2) * r) := by
        rw [hsum, hsum', ← Finset.sum_sub_distrib]
        simp_rw [← sub_smul]
        exact hinner
      rw [norm_sub_rev (∑ y, K' y • w' y) (∑ y, K' y • v y)]
      exact (add_le_add hi htail).trans_eq (by ring)

end SigmaModel.CompactMinimumComparison

