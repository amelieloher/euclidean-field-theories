module

public import SigmaModel.Proofs.Step.FormalBounds.OriginNorm

/-!
# Geometry of the assigned origins (L1924, L1934, L1962)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {p : BoundParams}

private theorem dist_self_eq {G : Type} [AddCommGroup G] (T : Periods G) (x : G) :
    T.dist x x = 0 :=
  le_antisymm ((ObsEnergy.dist_le T (z := 0) (by simp)).trans (by simp [euclNorm]))
    (dist_nonneg T x x)

private theorem dist_step_le {G : Type} [AddCommGroup G] (T : Periods G) (x : G) (μ : Fin 2) :
    T.dist x (x + T.step μ) ≤ 1 := by
  rw [← unit_length μ]
  exact ObsEnergy.dist_le T (by simp [Periods.step])

theorem uniform_siteWeight :
    UniformOriginWeight (p := p) fineSite (fun d => d.I.siteWeight) := by
  apply origin_weight_of_support uniform_mass_fine (R := 2 * p.l) (by positivity)
  · intro d Y x
    classical
    unfold FormalInput.siteWeight
    split_ifs <;> norm_num
  · intro d Y x hx
    have hp : d.I.parent x = Y := by
      by_contra hn
      exact hx (by simp [FormalInput.siteWeight, hn])
    have h := SquareNormal.parent_base_dist d.lawful d.coarse x
    change d.I.fine.dist (coarseBase d (d.I.parent x)) x ≤ _ at h
    simpa only [hp, fineSite, id_eq, d.side_eq] using h

private theorem fine_end_near (d : BoundData p) (Y : d.X') (e : EdgeOf d.X)
    (h : endWeight d.I.grid d.I.fine d.I.coarse e Y ≠ 0) :
    d.I.fine.dist (coarseBase d Y) e.1 ≤ 2 * p.l + 1 := by
  classical
  have he : d.I.parent e.1 = Y ∨ d.I.parent (d.I.fine.tip e) = Y := by
    by_contra hn
    push Not at hn
    simp only [FormalInput.parent] at hn
    exact h (by simp [endWeight, hn.1, hn.2])
  rcases he with he | he
  · have hd := SquareNormal.parent_base_dist d.lawful d.coarse e.1
    change d.I.fine.dist (coarseBase d (d.I.parent e.1)) e.1 ≤ _ at hd
    rw [he, d.side_eq] at hd
    linarith
  · have hd := SquareNormal.parent_base_dist d.lawful d.coarse (d.I.fine.tip e)
    change d.I.fine.dist (coarseBase d (d.I.parent (d.I.fine.tip e))) (d.I.fine.tip e) ≤ _ at hd
    rw [he, d.side_eq] at hd
    have hstep := dist_step_le d.I.fine e.1 e.2
    have htri := dist_triangle d.I.fine (coarseBase d Y) (d.I.fine.tip e) e.1
    rw [dist_symm d.I.fine (d.I.fine.tip e) e.1] at htri
    change d.I.fine.dist e.1 (d.I.fine.tip e) ≤ 1 at hstep
    linarith

theorem uniform_rowWeight :
    UniformOriginWeight (p := p) fullRowBase (fun d => d.I.rowWeight) := by
  apply origin_weight_of_support uniform_mass_full (R := 2 * p.l + 1) (by positivity)
  · intro d Y h
    classical
    cases h with
    | inl r =>
      change |endWeight d.I.grid d.I.fine d.I.coarse r.2 Y| ≤ _
      unfold endWeight
      split_ifs <;> norm_num
    | inr Z =>
      change |if Z = Y then (1 : ℝ) else 0| ≤ _
      split_ifs <;> norm_num
  · intro d Y h hh
    classical
    cases h with
    | inl r => exact fine_end_near d Y r.2 hh
    | inr Z =>
      have he : Z = Y := by
        by_contra hn
        exact hh (by simp [FormalInput.rowWeight, hn])
      change d.I.fine.dist (coarseBase d Y) (coarseBase d Z) ≤ _
      rw [he, dist_self_eq]
      positivity

private theorem coarse_bond_near (d : BoundData p) (Y : d.X') (r : RowOf d.X')
    (h : d.I.bondWeight Y r ≠ 0) :
    d.I.fine.dist (coarseBase d Y) (coarseRowBase d r) ≤ p.l := by
  classical
  have he : r.2.1 = Y ∨ d.I.coarse.tip r.2 = Y := by
    by_contra hn
    push Not at hn
    exact h (by simp [FormalInput.bondWeight, coarseEndWeight, hn.1, hn.2])
  have hd := base_dist_upper d.I d.lawful d.coarse Y r.2.1
  change d.I.fine.dist (coarseBase d Y) (coarseRowBase d r) ≤ _ at hd
  have hnear : d.I.coarse.dist Y r.2.1 ≤ 1 := by
    rcases he with he | he
    · rw [he, dist_self_eq]
      norm_num
    · rw [← he, dist_symm d.I.coarse]
      exact dist_step_le d.I.coarse r.2.1 r.2.2
  rw [d.side_eq] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg _)).trans_eq (mul_one _))

private theorem bondWeight_le_one (d : BoundData p) (Y : d.X') (r : RowOf d.X') :
    |d.I.bondWeight Y r| ≤ 1 := by
  classical
  unfold FormalInput.bondWeight coarseEndWeight
  split_ifs <;> norm_num

theorem uniform_bondWeight :
    UniformOriginWeight (p := p) coarseRowBase (fun d => d.I.bondWeight) :=
  origin_weight_of_support uniform_mass_coarseRows (Nat.cast_nonneg p.l)
    bondWeight_le_one coarse_bond_near

private theorem corner_near (d : BoundData p) (Y Z : d.X') (h : cornerWeight d.I.coarse Z Y ≠ 0) :
    d.I.coarse.dist Y Z ≤ 2 := by
  classical
  have he : Z = Y ∨ Z + d.I.coarse.step 0 = Y ∨ Z + d.I.coarse.step 1 = Y ∨
      Z + d.I.coarse.step 0 + d.I.coarse.step 1 = Y := by
    by_contra hn
    push Not at hn
    exact h (by simp [cornerWeight, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2])
  rcases he with he | he | he | he
  · rw [he, dist_self_eq]
    norm_num
  · rw [← he, dist_symm d.I.coarse]
    exact (dist_step_le d.I.coarse Z 0).trans (by norm_num)
  · rw [← he, dist_symm d.I.coarse]
    exact (dist_step_le d.I.coarse Z 1).trans (by norm_num)
  · rw [← he, dist_symm d.I.coarse]
    have ht := dist_triangle d.I.coarse Z (Z + d.I.coarse.step 0)
      (Z + d.I.coarse.step 0 + d.I.coarse.step 1)
    linarith [dist_step_le d.I.coarse Z 0, dist_step_le d.I.coarse (Z + d.I.coarse.step 0) 1]

theorem uniform_normalWeight :
    UniformOriginWeight (p := p) normalRowBase (fun d => d.I.normalWeight) := by
  apply origin_weight_of_support uniform_mass_normal (R := 2 * p.l) (by positivity)
  · intro d Y h
    classical
    cases h with
    | inl r => exact bondWeight_le_one d Y r
    | inr Z =>
      change |cornerWeight d.I.coarse Z Y| ≤ _
      unfold cornerWeight
      split_ifs <;> norm_num
  · intro d Y h hh
    cases h with
    | inl r =>
      exact (coarse_bond_near d Y r hh).trans (by linarith [Nat.cast_nonneg (α := ℝ) p.l])
    | inr Z =>
      have hd := base_dist_upper d.I d.lawful d.coarse Y Z
      rw [d.side_eq] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left (corner_near d Y Z hh)
        (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))

end SigmaModel.FormalBoundsEstimates
