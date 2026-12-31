module

public import SigmaModel.Proofs.Compact.Transfer.GridGeometry
public import SigmaModel.Proofs.Compact.Transfer.Prediction
import Mathlib.Tactic.FinCases

/-! Local block paths and coarse chord bounds, P2:L1471–1475. -/

public section

namespace SigmaModel.CompactTransfer

open Compact Bg.PathGeometry

private def blockPoint (g : Grid) (Y : g.Y) (i j : ℕ) : g.X :=
  ((axisStart g.L g.remainder Y.1.val + i : ℕ),
    (axisStart g.L g.remainder Y.2.val + j : ℕ))

private def corner (g : Grid) (Y : g.Y) : g.X := blockPoint g Y 0 0

private theorem width_pos (g : Grid) (hg : g.Legal) (k : ℕ) : 0 < g.width k := by
  have := hg.2.1
  unfold Grid.width
  split <;> omega

private theorem width_le (g : Grid) (k : ℕ) : g.width k ≤ g.L + 1 := by
  unfold Grid.width
  split <;> omega

private theorem index_blockPoint (g : Grid) (hg : g.Legal) (Y : g.Y) (i j : ℕ)
    (hi : i < g.width Y.1.val) (hj : j < g.width Y.2.val) :
    g.index (blockPoint g Y i j) = Y := by
  obtain ⟨h₁,h₂⟩ := axis_in_block g hg Y.1 i hi
  obtain ⟨h₃,h₄⟩ := axis_in_block g hg Y.2 j hj
  unfold Grid.index blockPoint
  rw [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₃, h₂, h₄]
  simp

private theorem blockPoint_succ₁ (g : Grid) (Y : g.Y) (i j : ℕ) :
    blockPoint g Y (i+1) j = blockPoint g Y i j + step g.fine g.fine 0 := by
  simp [blockPoint, step, Nat.cast_add, add_assoc]

private theorem blockPoint_succ₂ (g : Grid) (Y : g.Y) (i j : ℕ) :
    blockPoint g Y i (j+1) = blockPoint g Y i j + step g.fine g.fine 1 := by
  simp [blockPoint, step, Nat.cast_add, add_assoc]

private theorem blockPoint_repr (g : Grid) (hg : g.Legal) (x : g.X) :
    ∃ i < g.width (g.index x).1.val, ∃ j < g.width (g.index x).2.val,
      blockPoint g (g.index x) i j = x := by
  have h₁ := partition_index g hg x 0
  have h₂ := partition_index g hg x 1
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false] at h₁ h₂
  rw [start_succ] at h₁ h₂
  refine ⟨x.1.val - axisStart g.L g.remainder (g.index x).1.val, by omega,
    x.2.val - axisStart g.L g.remainder (g.index x).2.val, by omega, ?_⟩
  unfold blockPoint
  apply Prod.ext
  · change ((axisStart g.L g.remainder (g.index x).1.val +
      (x.1.val - axisStart g.L g.remainder (g.index x).1.val) : ℕ) : ZMod g.fine) = x.1
    rw [show axisStart g.L g.remainder (g.index x).1.val +
      (x.1.val - axisStart g.L g.remainder (g.index x).1.val) = x.1.val by omega]
    simp
  · change ((axisStart g.L g.remainder (g.index x).2.val +
      (x.2.val - axisStart g.L g.remainder (g.index x).2.val) : ℕ) : ZMod g.fine) = x.2
    rw [show axisStart g.L g.remainder (g.index x).2.val +
      (x.2.val - axisStart g.L g.remainder (g.index x).2.val) = x.2.val by omega]
    simp

private theorem chain_norm {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    (m : ℕ) (u : ℝ) (h : ∀ k < m, ‖f (k+1) - f k‖ ≤ u) :
    ‖f m - f 0‖ ≤ m * u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ := ih (fun k hk => h k (by omega))
    have h₁ := h m (by omega)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f m) _).trans (by push_cast; linarith)

private theorem corner_dist {g : Grid} (hg : g.Legal) {n : ℕ} (q : Config g.X n)
    (Y : g.Y) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ e : Bond g.fine, g.index e.1 = Y → chord q e ≤ u)
    (x : g.X) (hx : g.index x = Y) :
    ‖(q x : Amb n) - q (corner g Y)‖ ≤ 2 * (g.L + 1) * u := by
  obtain ⟨i, hi, j, hj, hx'⟩ := blockPoint_repr g hg x
  rw [hx] at hi hj hx'
  have h₁ := chain_norm (fun k => (q (blockPoint g Y k 0) : Amb n)) i u (by
    intro k hk
    rw [blockPoint_succ₁]
    simpa only [chord, Bond.tip, norm_sub_rev] using
      h ⟨blockPoint g Y k 0, 0⟩ (index_blockPoint g hg Y k 0 (hk.trans hi) (width_pos g hg _)))
  have h₂ := chain_norm (fun k => (q (blockPoint g Y i k) : Amb n)) j u (by
    intro k hk
    rw [blockPoint_succ₂]
    simpa only [chord, Bond.tip, norm_sub_rev] using
      h ⟨blockPoint g Y i k, 1⟩ (index_blockPoint g hg Y i k hi (hk.trans hj)))
  have h₃ : (i : ℝ) ≤ g.L + 1 := by exact_mod_cast (hi.le.trans (width_le g _))
  have h₄ : (j : ℝ) ≤ g.L + 1 := by exact_mod_cast (hj.le.trans (width_le g _))
  rw [← hx']
  unfold corner
  exact (norm_sub_le_norm_sub_add_norm_sub _ (q (blockPoint g Y i 0) : Amb n) _).trans
    (by nlinarith [mul_le_mul_of_nonneg_right h₃ hu, mul_le_mul_of_nonneg_right h₄ hu])

private theorem start_next (g : Grid) (hg : g.Legal) (y : ZMod g.coarse) :
    (axisStart g.L g.remainder (y + 1).val : ZMod g.fine) =
      (axisStart g.L g.remainder y.val + g.width y.val : ℕ) := by
  have hval : (y + 1).val = (y.val + 1) % g.coarse := by
    rw [← ZMod.natCast_zmod_val y, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
    simp
  by_cases hw : y.val + 1 = g.coarse
  · rw [← start_succ, hval, hw, Nat.mod_self, start_end g hg]
    simp [axisStart]
  · have hh : y.val + 1 < g.coarse := by have := ZMod.val_lt y; omega
    rw [hval, Nat.mod_eq_of_lt hh, start_succ]

private theorem corner_next₁ (g : Grid) (hg : g.Legal) (Y : g.Y) :
    corner g (Y + step g.coarse g.coarse 0) = blockPoint g Y (g.width Y.1.val) 0 := by
  apply Prod.ext
  · simpa [corner, blockPoint, step] using start_next g hg Y.1
  · simp [corner, blockPoint, step]

private theorem corner_next₂ (g : Grid) (hg : g.Legal) (Y : g.Y) :
    corner g (Y + step g.coarse g.coarse 1) = blockPoint g Y 0 (g.width Y.2.val) := by
  apply Prod.ext
  · simp [corner, blockPoint, step]
  · simpa [corner, blockPoint, step] using start_next g hg Y.2

private theorem corner_next_bound {g : Grid} (hg : g.Legal) {n : ℕ}
    (q : Config g.X n) (Y : g.Y) (μ : Fin 2) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ e : Bond g.fine, g.index e.1 = Y → chord q e ≤ u) :
    ‖(q (corner g (Y + step g.coarse g.coarse μ)) : Amb n) - q (corner g Y)‖ ≤
      (g.L + 1) * u := by
  fin_cases μ
  · change ‖(q (corner g (Y + step g.coarse g.coarse 0)) : Amb n) - q (corner g Y)‖ ≤ _
    rw [corner_next₁ g hg]
    refine (chain_norm (fun k => (q (blockPoint g Y k 0) : Amb n))
      (g.width Y.1.val) u ?_).trans ?_
    · intro k hk
      rw [blockPoint_succ₁]
      simpa only [chord, Bond.tip, norm_sub_rev] using
        h ⟨blockPoint g Y k 0, 0⟩ (index_blockPoint g hg Y k 0 hk (width_pos g hg _))
    · apply mul_le_mul_of_nonneg_right _ hu
      exact_mod_cast width_le g Y.1.val
  · change ‖(q (corner g (Y + step g.coarse g.coarse 1)) : Amb n) - q (corner g Y)‖ ≤ _
    rw [corner_next₂ g hg]
    refine (chain_norm (fun k => (q (blockPoint g Y 0 k) : Amb n))
      (g.width Y.2.val) u ?_).trans ?_
    · intro k hk
      rw [blockPoint_succ₂]
      simpa only [chord, Bond.tip, norm_sub_rev] using
        h ⟨blockPoint g Y 0 k, 1⟩ (index_blockPoint g hg Y 0 k (width_pos g hg _) hk)
    · apply mul_le_mul_of_nonneg_right _ hu
      exact_mod_cast width_le g Y.2.val

private theorem mean_corner {g : Grid} (hg : g.Legal) {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsBump φ) (q : Config g.X n) (Y : g.Y) (u : ℝ) (hu : 0 ≤ u)
    (hm : 1 / 2 < ‖g.mean φ q Y‖)
    (h : ∀ e : Bond g.fine, g.index e.1 = Y → chord q e ≤ u) :
    ‖hat (g.mean φ q Y) - (q (corner g Y) : Amb n)‖ ≤ 8 * (g.L + 1) * u := by
  have hs := Q_sum_of_mean_ne_zero g φ q Y (by
    intro he
    rw [he, norm_zero] at hm
    linarith)
  have he : g.mean φ q Y - (q (corner g Y) : Amb n) =
      ∑ x, g.Q φ Y x • ((q x : Amb n) - q (corner g Y)) := by
    simp only [Grid.mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  have hmean : ‖g.mean φ q Y - (q (corner g Y) : Amb n)‖ ≤ 2 * (g.L + 1) * u := by
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x, g.Q φ Y x * (2 * (g.L + 1) * u) := by
        apply Finset.sum_le_sum
        intro x _
        rw [norm_smul, Real.norm_of_nonneg (Q_nonneg g hφ Y x)]
        by_cases hx : g.Q φ Y x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left (corner_dist hg q Y u hu h x
            (Q_support g φ Y x hx)) (Q_nonneg g hφ Y x)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hnorm := normalize_distance (g.mean φ q Y) (q (corner g Y) : Amb n) hm (by simp)
  simp only [hat, show ‖(q (corner g Y) : Amb n)‖ = 1 by simp, inv_one, one_smul] at hnorm ⊢
  linarith

theorem fine_to_coarse {g : Grid} (hg : g.Legal) {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsBump φ) (q : Config g.X n) (V : Config g.Y n) (u : ℝ) (hu : 0 ≤ u)
    (near : g.Y → Prop) (hm : ∀ Y, 1 / 2 < ‖g.mean φ q Y‖)
    (hf : ∀ e : Bond g.fine, near (g.index e.1) ∨ near (g.index e.tip) → chord q e ≤ u)
    (hn : ∀ Y, near Y → g.noiseChord φ q V Y ≤ u) :
    (∀ x, near (g.index x) →
      ‖(q x : Amb n) - V (g.index x)‖ ≤ (10 * (g.L + 1) + 1) * u) ∧
    (∀ e : Bond g.coarse, near e.1 → near e.tip →
      chord V e ≤ (17 * (g.L + 1) + 2) * u) := by
  have hcorner (Y : g.Y) (hy : near Y) :
      ‖(V Y : Amb n) - q (corner g Y)‖ ≤ (8 * (g.L + 1) + 1) * u := by
    have h₁ := mean_corner hg hφ q Y u hu (hm Y) (fun e he => hf e (Or.inl (he ▸ hy)))
    have h₂ := hn Y hy
    unfold Grid.noiseChord at h₂
    exact (norm_sub_le_norm_sub_add_norm_sub _ (hat (g.mean φ q Y)) _).trans (by linarith)
  constructor
  · intro x hx
    have h₁ := corner_dist hg q (g.index x) u hu
      (fun e he => hf e (Or.inl (he ▸ hx))) x rfl
    have h₂ := hcorner (g.index x) hx
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q (corner g (g.index x)) : Amb n) _).trans
      (by rw [norm_sub_rev (q (corner g (g.index x)) : Amb n) (V (g.index x) : Amb n)]; linarith)
  · intro e he ht
    have h₁ := hcorner e.1 he
    have h₂ := hcorner e.tip ht
    have h₃ := corner_next_bound hg q e.1 e.2 u hu (fun f hf' => hf f (Or.inl (hf' ▸ he)))
    change ‖(q (corner g e.tip) : Amb n) - q (corner g e.1)‖ ≤ _ at h₃
    unfold chord
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (V e.1 : Amb n) (q (corner g e.1) : Amb n)
      (V e.tip : Amb n)
    have h₅ := norm_sub_le_norm_sub_add_norm_sub (q (corner g e.1) : Amb n)
      (q (corner g e.tip) : Amb n) (V e.tip : Amb n)
    rw [norm_sub_rev (q (corner g e.1) : Amb n) (q (corner g e.tip) : Amb n),
      norm_sub_rev (q (corner g e.tip) : Amb n) (V e.tip : Amb n)] at h₅
    linarith

end SigmaModel.CompactTransfer

