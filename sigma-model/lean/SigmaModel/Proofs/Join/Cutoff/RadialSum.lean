module

public import SigmaModel.Proofs.Join.Cutoff.BoxShells

/-! Radial sums and bond costs on the coordinate boxes, L1 (P2:L4167–4169 replaced). -/

public section

namespace SigmaModel.JoinCutoff

open Compact

/-- Sum a radial function using the exact shell cardinalities. -/
theorem sum_radial {p : ℕ} (o : Site p p) (b : ℕ) (hp : JoinFits p b) (f : ℕ → ℝ) :
    ∑ x ∈ ball o b, f (joinRadius o x) =
      f 0 + ∑ n ∈ Finset.range b, (8 * ((n : ℝ) + 1)) * f (n + 1) := by
  induction b with
  | zero =>
    have h : ball o 0 = {o} := by ext x; simp [ball, square]
    simp [h, joinRadius]
  | succ b ih =>
    have hp' : JoinFits p b := hp.imp id (fun h => by omega)
    have h := Finset.sum_sdiff (f := fun x => f (joinRadius o x))
      (JoinBoxGeometry.proof p o b (b + 1) (by omega))
    have he : ∑ x ∈ joinRing o (b + 1), f (joinRadius o x) =
        (8 * ((b : ℝ) + 1)) * f (b + 1) := by
      calc
        _ = ∑ _x ∈ joinRing o (b + 1), f (b + 1) :=
          Finset.sum_congr rfl (fun x hx => by rw [(mem_ring_iff o x (by omega)).mp hx])
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, (JoinBoxShells.proof p (b + 1) hp o).2.2.1
            (by omega)]
          push_cast
          ring
    have hh : joinRing o (b + 1) = ball o (b + 1) \ ball o b := by simp [joinRing]
    rw [hh] at he
    rw [← h, he, ih hp', Finset.sum_range_succ]
    ring

/-- The radius bounds also hold for the negative coordinate steps. -/
theorem radius_sub_step {p : ℕ} (o x : Site p p) (i : Fin 2) :
    joinRadius o (x - step p p i) ≤ joinRadius o x + 1 ∧
    joinRadius o x ≤ joinRadius o (x - step p p i) + 1 := by
  have h := radius_step o (x - step p p i) i
  rw [sub_add_cancel] at h
  exact h.symm

private theorem radial_diff_sq (u : ℕ → ℝ) {n m : ℕ}
    (h₁ : m ≤ n + 2) (h₂ : n ≤ m) :
    (u (n + 1) - u m) ^ 2 ≤
      |u (n + 1) - u n| ^ 2 + |u (n + 2) - u (n + 1)| ^ 2 := by
  have h : m = n ∨ m = n + 1 ∨ m = n + 2 := by omega
  rcases h with hm | hm | hm
  · rw [hm, sq_abs, sq_abs]
    linarith [sq_nonneg (u (n + 2) - u (n + 1))]
  · rw [hm, sub_self]
    norm_num
    positivity
  · rw [hm, sq_abs, sq_abs]
    nlinarith [sq_nonneg (u (n + 1) - u n)]

/-- Uniform bond-cost bound at a positive radius in terms of its two adjacent increments. -/
theorem radial_cost_le {p : ℕ} (o x : Site p p) (u : ℕ → ℝ) (n : ℕ)
    (hn : joinRadius o x = n + 1) :
    joinCutoffCost (fun y => u (joinRadius o y)) x ≤
      48 * (|u (n + 1) - u n| ^ 2 + |u (n + 2) - u (n + 1)| ^ 2) := by
  let S := |u (n + 1) - u n| ^ 2 + |u (n + 2) - u (n + 1)| ^ 2
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have h (y : Site p p) (hm : joinRadius o y ≤ joinRadius o x + 1)
      (hm' : joinRadius o x ≤ joinRadius o y + 1) :
      (u (joinRadius o x) - u (joinRadius o y)) ^ 2 ≤ S := by
    rw [hn]
    exact radial_diff_sq u (by omega) (by omega)
  have hsum : ∑ i : Fin 2,
      ((u (joinRadius o x) - u (joinRadius o (x + step p p i))) ^ 2 +
        (u (joinRadius o x) - u (joinRadius o (x - step p p i))) ^ 2) ≤ 4 * S := by
    calc
      _ ≤ ∑ _i : Fin 2, (S + S) := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add (h _ (radius_step o x i).1 (radius_step o x i).2)
          (h _ (radius_sub_step o x i).1 (radius_sub_step o x i).2)
      _ = _ := by simp; ring
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  unfold joinCutoffCost
  dsimp only
  calc
    _ ≤ 6 * Real.sqrt 2 * (4 * S) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 48 * S := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hsqrt)]

/-- A profile constant on a radius and its adjacent radii has zero bond cost there. -/
theorem radial_cost_zero {p : ℕ} (o x : Site p p) (u : ℕ → ℝ) {c : ℝ}
    (h : ∀ n ≤ joinRadius o x + 1, joinRadius o x ≤ n + 1 → u n = c) :
    joinCutoffCost (fun y => u (joinRadius o y)) x = 0 := by
  unfold joinCutoffCost
  have h₀ := h (joinRadius o x) (by omega) (by omega)
  have he : ∑ i : Fin 2, ((u (joinRadius o x) - u (joinRadius o (x + step p p i))) ^ 2 +
      (u (joinRadius o x) - u (joinRadius o (x - step p p i))) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [h₀, h _ (radius_step o x i).1 (radius_step o x i).2,
      h _ (radius_sub_step o x i).1 (radius_sub_step o x i).2]
    ring
  rw [he, mul_zero]

end SigmaModel.JoinCutoff
