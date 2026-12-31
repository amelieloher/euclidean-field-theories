module

public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore

/-! The coefficient scale sum of L4915. -/

public section

namespace SigmaModel.CostLiftOne

theorem sum_budget {L k : ℕ} (hL : 2 ≤ L) {β C D Csum ρ N : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C) (_hD : 0 ≤ D) (hρ : 0 < ρ) (hN : 0 ≤ N)
    (B : ℕ → ℝ) (hB : ∀ i ≤ k, 1 ≤ B i)
    (hs : 1 + (∑ i ∈ Finset.range k, ρ ^ (k-i-1) * (B i / B k)^(1/2 : ℝ)) ≤ Csum) :
    C * (L : ℝ)^k * Real.sqrt (B k / β) * N +
      (∑ i : Fin k, C * (L : ℝ)^i.val * Real.sqrt (B i / β) *
        (D * ρ^(k-i.val-1) * (L : ℝ)^(k-i.val) * N)) ≤
      (C * max 1 D * Csum) * (L : ℝ)^k * Real.sqrt (B k / β) * N := by
  let A := C * max 1 D * (L : ℝ)^k * Real.sqrt (B k / β) * N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbase : C * (L : ℝ)^k * Real.sqrt (B k / β) * N ≤ A := by
    dsimp [A]
    gcongr
    exact le_mul_of_one_le_right hC (le_max_left (1 : ℝ) D)
  have hstep (i : Fin k) :
      C * (L : ℝ)^i.val * Real.sqrt (B i / β) *
        (D * ρ^(k-i.val-1) * (L : ℝ)^(k-i.val) * N) ≤
      A * (ρ^(k-i.val-1) * (B i / B k)^(1/2 : ℝ)) := by
    have hBk : 0 < B k := by linarith [hB k le_rfl]
    have hBi : 0 ≤ B i := by linarith [hB i i.isLt.le]
    have hsqrt : Real.sqrt (B i / β) =
        Real.sqrt (B k / β) * (B i / B k)^(1/2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    rw [hsqrt]
    calc
      _ ≤ C * (L : ℝ)^i.val *
          (Real.sqrt (B k / β) * (B i / B k)^(1/2 : ℝ)) *
          (max 1 D * ρ^(k-i.val-1) * (L : ℝ)^(k-i.val) * N) := by
        gcongr
        exact le_max_right _ _
      _ = _ := by
        dsimp [A]
        -- The two scale powers combine to the top scale.
        have he : (L : ℝ)^k = (L : ℝ)^i.val * (L : ℝ)^(k-i.val) := by
          rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
        rw [he]
        ring
  calc
    _ ≤ A + ∑ i : Fin k, A * (ρ^(k-i.val-1) * (B i / B k)^(1/2 : ℝ)) :=
      add_le_add hbase (Finset.sum_le_sum fun i _ => hstep i)
    _ = A * (1 + ∑ i ∈ Finset.range k, ρ ^ (k-i-1) * (B i / B k)^(1/2 : ℝ)) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
        (fun i => ρ ^ (k-i-1) * (B i / B k)^(1/2 : ℝ))]
      ring
    _ ≤ A * Csum := mul_le_mul_of_nonneg_left hs hA
    _ = _ := by dsimp [A]; ring

end SigmaModel.CostLiftOne
