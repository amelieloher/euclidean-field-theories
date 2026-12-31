module

public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Proofs.Compact.Transfer.Spatial

/-! Cutoff geometry for CompactReplaceCaccioppoli (P2:L1320–1351). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace Bg.PathGeometry

noncomputable section

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
theorem cutoff_bounds (o x : Site R R) (l : ℝ) :
    0 ≤ cutoff o x l ∧ cutoff o x l ≤ 1 := by
  unfold cutoff
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

omit [NeZero R] in
theorem cutoff_pos_dist {o x : Site R R} {l : ℝ} (hl : 0 < l)
    (h : 0 < cutoff o x l) : (siteMaxDist o x : ℝ) < l / 4 := by
  unfold cutoff at h
  rw [lt_max_iff] at h
  have h' := (lt_min_iff.mp (h.resolve_left (lt_irrefl _))).2
  change 0 < 2 - 8 * (siteMaxDist o x : ℝ) / l at h'
  rw [sub_pos, div_lt_iff₀ hl] at h'
  linarith

theorem cutoff_lipschitz (o x y : Site R R) {l : ℝ} (hl : 0 < l) :
    |cutoff o x l - cutoff o y l| ≤ 8 / l * siteDist x y := by
  have hd : |(siteMaxDist o x : ℝ) - siteMaxDist o y| ≤ siteDist x y := by
    rw [abs_le]
    have h₁ := ScreenChains.maxDist_triangle o x y
    have h₂ := ScreenChains.maxDist_triangle o y x
    rw [ScreenChains.maxDist_comm y x] at h₂
    have h₃ := CompactTransfer.maxDist_le_dist x y
    have h₄ : (siteMaxDist o y : ℝ) ≤ siteMaxDist o x + siteDist x y := by
      exact_mod_cast (show siteMaxDist o y ≤ siteMaxDist o x + siteDist x y by omega)
    have h₅ : (siteMaxDist o x : ℝ) ≤ siteMaxDist o y + siteDist x y := by
      exact_mod_cast (show siteMaxDist o x ≤ siteMaxDist o y + siteDist x y by omega)
    constructor <;> linarith
  have hclamp (a b D : ℝ) (hD : 0 ≤ D) (h : |a - b| ≤ D) :
      |max 0 (min 1 a) - max 0 (min 1 b)| ≤ D := by
    rw [abs_le] at h ⊢
    rcases h with ⟨h₁,h₂⟩
    constructor <;> simp only [max_def, min_def] <;> (repeat' split) <;> linarith
  apply hclamp _ _ _ (by positivity)
  change |2 - 8 * (siteMaxDist o x : ℝ) / l -
      (2 - 8 * (siteMaxDist o y : ℝ) / l)| ≤ _
  rw [show 2 - 8 * (siteMaxDist o x : ℝ) / l -
      (2 - 8 * (siteMaxDist o y : ℝ) / l) =
      -(8/l) * ((siteMaxDist o x : ℝ) - siteMaxDist o y) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 8/l)]
  gcongr

theorem ball_mem_real {o x : Site R R} {l : ℝ} (hl : 0 ≤ l) :
    x ∈ ball o (radius l) ↔ (siteMaxDist o x : ℝ) ≤ l := by
  rw [CompactTransfer.ball_iff, radius, Nat.le_floor_iff hl]

theorem maxDist_step (o x : Site R R) (i : Fin 2) :
    siteMaxDist o (x + step R R i) ≤ siteMaxDist o x + 1 :=
  (ScreenChains.maxDist_triangle o x _).trans
    (Nat.add_le_add_left ((CompactTransfer.maxDist_le_dist _ _).trans
      (dist_step_le (x,i))) _)

omit [NeZero R] in
theorem ball_card_bound (o : Site R R) (r : ℕ) :
    (ball o r).card ≤ (2*r+1)^2 := by
  unfold ball square
  exact Finset.card_image_le.trans (by simp [pow_two])

end
end SigmaModel.ReplaceCaccioppoli
