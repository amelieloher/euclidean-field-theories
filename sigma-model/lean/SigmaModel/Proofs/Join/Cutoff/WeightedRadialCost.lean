module

public import SigmaModel.Proofs.Join.Cutoff.RadialSum

/-! Weighted radial bond sum for JoinLogCutoff, L1 (P2:L4167–4169 replaced). -/

public section

namespace SigmaModel.JoinCutoff

open Compact

/-- Shell summation reduces a weighted radial bond cost to adjacent radial increments. -/
theorem weighted_radial_cost {p : ℕ} (o : Site p p) (b : ℕ) (hp : JoinFits p b)
    (u : ℕ → ℝ) (w : ℕ → ℝ) (D : ℝ) (hw : ∀ n, 0 ≤ w n)
    (h0 : u 0 = u 1)
    (hb : u b = u (b + 1))
    (hd : ∀ n : ℕ, ((n : ℝ) + 1) * |u (n + 1) - u n| ≤ D) :
    ∑ x ∈ ball o b, joinCutoffCost (fun y => u (joinRadius o y)) x * w (joinRadius o x) ≤
      384 * D * ∑ n ∈ Finset.range b,
        |u (n + 1) - u n| * (w n + w (n + 1)) := by
  let d n := |u (n + 1) - u n|
  let f : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | k + 1 => 48 * (d k ^ 2 + d (k + 1) ^ 2) * w (k + 1)
  have hcost (x : Site p p) :
      joinCutoffCost (fun y => u (joinRadius o y)) x * w (joinRadius o x) ≤
        f (joinRadius o x) := by
    cases he : joinRadius o x with
    | zero =>
      have hz := radial_cost_zero o x u (c := u 0) (fun n hn _ => by
        have h : n = 0 ∨ n = 1 := by omega
        rcases h with rfl | rfl <;> simp [h0])
      rw [hz, zero_mul]
    | succ n =>
      exact mul_le_mul_of_nonneg_right (radial_cost_le o x u n he) (hw _)
  have hzero : d 0 = 0 := by simp [d, h0]
  have hlast : d b = 0 := by simp [d, hb]
  have hshift : ∑ n ∈ Finset.range b, d (n + 1) * w (n + 1) =
      ∑ n ∈ Finset.range b, d n * w n := by
    have h₁ := Finset.sum_range_succ (fun n => d n * w n) b
    have h₂ := Finset.sum_range_succ' (fun n => d n * w n) b
    rw [hzero, zero_mul] at h₂
    rw [hlast, zero_mul] at h₁
    linarith
  have hpoint (n : ℕ) :
      (8 * ((n : ℝ) + 1)) * f (n + 1) ≤
        384 * D * ((d n + d (n + 1)) * w (n + 1)) := by
    have h₁ := mul_le_mul_of_nonneg_right (hd n) (abs_nonneg (u (n + 1) - u n))
    have h₂ := mul_le_mul_of_nonneg_right (hd (n + 1))
      (abs_nonneg (u (n + 2) - u (n + 1)))
    have h₃ : 0 ≤ d (n + 1) ^ 2 := sq_nonneg _
    change ((n : ℝ) + 1) * d n * d n ≤ D * d n at h₁
    change (((n + 1 : ℕ) : ℝ) + 1) * d (n + 1) * d (n + 1) ≤ D * d (n + 1) at h₂
    push_cast at h₂
    have he : ((n : ℝ) + 1) * (d n ^ 2 + d (n + 1) ^ 2) ≤ D * (d n + d (n + 1)) := by
      nlinarith
    have hm := mul_le_mul_of_nonneg_right he (hw (n + 1))
    dsimp only [f]
    nlinarith
  calc
    _ ≤ ∑ x ∈ ball o b, f (joinRadius o x) := Finset.sum_le_sum (fun x _ => hcost x)
    _ = ∑ n ∈ Finset.range b, (8 * ((n : ℝ) + 1)) * f (n + 1) := by
      rw [sum_radial o b hp, show f 0 = 0 from rfl, zero_add]
    _ ≤ ∑ n ∈ Finset.range b, 384 * D * ((d n + d (n + 1)) * w (n + 1)) :=
      Finset.sum_le_sum (fun n _ => hpoint n)
    _ = _ := by
      rw [← Finset.mul_sum]
      change _ = 384 * D * ∑ n ∈ Finset.range b, d n * (w n + w (n + 1))
      simp only [add_mul, mul_add, Finset.sum_add_distrib, hshift]
      ring

end SigmaModel.JoinCutoff
