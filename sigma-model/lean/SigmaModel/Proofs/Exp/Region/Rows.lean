module

public import SigmaModel.Proofs.Exp.Region.EnergyValues

/-!
# Affine and stationary squares for RegionFree (L1433–L1437, L1501–L1505)

The affine row and its free-coordinate correction retain the same local
values, and hence so do the subtracted and stationary squares.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

include h

theorem row_read {a : Lattice} (ha : Core X C a) {r : RowOf G ⊕ G'}
    (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ)) :
    r ∈ X.rows B m ↔ r ∈ X.rows S m := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  cases r with
  | inl p =>
    have he := h.edge_read ha (e := p.2) (hr.mono (by linarith))
    have hs := edges_mono X h.read_subset he
    have hb := edges_mono X h.region hs
    simp [StepOn.rows,hs,hb]
  | inr Y =>
    have hs := h.read_subset (h.block_near ha (Y := Y) (hr.mono (by linarith)))
    have hb := h.region hs
    simp [StepOn.rows,hs,hb]

theorem phys_eq {a : Lattice} (ha : Core X C a) {r : RowOf G ⊕ G'}
    (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ)) :
    X.phys B q V r = X.phys S q' V r := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  cases r with
  | inl p =>
    have he := h.edge_read ha (e := p.2) (hr.mono (by linarith))
    have hs := edges_mono X h.read_subset he
    have hb := edges_mono X h.region hs
    simp only [StepOn.phys,dite_eq_left hs,dite_eq_left hb,StepOn.quad]
    rw [h.fine_energy_row false (fun _ => none) ha (hr.mono (by linarith)) p.1 hb hs,
      h.zw_eq false (fun _ => none) ha (r := .inl p) hr
        (.inl (p.1,⟨p.2,hb⟩)) (.inl (p.1,⟨p.2,hs⟩)) rfl rfl]
  | inr Y =>
    have hu := h.block_near ha (Y := Y) (hr.mono (by linarith))
    have hs := h.read_subset hu
    have hb := h.region hs
    simp only [StepOn.phys,dite_eq_left hs,dite_eq_left hb,StepOn.quad]
    rw [h.obs_eq false (fun _ => none) hu (by simp) hb hs,
      h.zw_eq false (fun _ => none) ha (r := .inr Y) hr
        (.inr ⟨Y,hb⟩) (.inr ⟨Y,hs⟩) rfl rfl]

theorem affine_eq {a : Lattice} (ha : Core X C a) {r : RowOf G ⊕ G'}
    (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ)) :
    X.affine sB r = X.affine sS r := by
  have hParent : ReadContext X B C V (X.parent V) (X.parent V) :=
    ⟨h.grid,h.coarse,h.scale,h.region,h.avg,fun _ _ => rfl⟩
  unfold StepOn.affine
  rw [hParent.phys_eq ha hr]
  congr 1
  apply Finset.sum_congr h.fixed_same
  intro x hx
  have hxU := h.fixed_read (x := x) (h.fixed_same.symm ▸ hx)
  rw [h.turn_eq hxU,h.coord_eq hxU]

theorem affineAt_eq {a : Lattice} (ha : Core X C a) {r : RowOf G ⊕ G'}
    (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ)) (z z' : G → Amb n)
    (hz : ∀ x ∈ X.sites U, z x = z' x) :
    X.affineAt sB z r = X.affineAt sS z' r := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  have hread (x : G) (hn : X.rowK r x ≠ 0) : x ∈ X.sites U := by
    have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast h.grid.side_pos
    apply h.site_near ha
    exact (hr.trans (row_close X h.grid h.coarse h.avg hn)).mono
      (by linarith [h.scale,cut_le X,range_le X])
  unfold StepOn.affineAt
  rw [h.affine_eq ha hr]
  congr 1
  calc
    _ = ∑ x ∈ X.free S m, X.rowK r x • z x := by
      symm
      apply Finset.sum_subset (free_mono X h.region m)
      intro x hx hxs
      have hn : X.rowK r x = 0 := by
        by_contra hn
        exact hxs ((h.free_iff (hread x hn)).mp hx)
      simp [hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hn : X.rowK r x = 0
      · simp [hn]
      · rw [hz x (hread x hn)]

theorem rowStat_eq {a : Lattice} (ha : Core X C a) {r : RowOf G ⊕ G'}
    (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ)) :
    X.rowStat sB r = X.rowStat sS r := by
  unfold StepOn.rowStat StepOn.resid
  rw [h.affineAt_eq ha hr _ _ (fun x hx => h.mean_eq hx)]

theorem rowRest_eq {a : Lattice} (ha : Core X C a) {r : RowOf G ⊕ G'}
    (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ)) :
    X.rowRest sB r = X.rowRest sS r := by
  unfold StepOn.rowRest
  rw [h.phys_eq ha hr,h.affineAt_eq ha hr _ _ (fun x hx => h.coord_eq hx)]

theorem rowFar_eq {a : Lattice} (ha : Core X C a) {r : RowOf G ⊕ G'}
    (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ)) :
    X.rowFar sB r = X.rowFar sS r := by
  unfold StepOn.rowFar
  rw [h.rowRest_eq ha hr,h.rowStat_eq ha hr]

theorem sel_eq {a : Lattice} (ha : Core X C a) {r : RowOf G ⊕ G'}
    (hr : Close X.T a (rowPos X r) (X.M / 16 : ℝ)) :
    (if r ∈ X.rows B m then ‖X.affineAt sB (X.coord V q) r‖ ^ 2 / 2 else 0) =
      (if r ∈ X.rows S m then ‖X.affineAt sS (X.coord V q') r‖ ^ 2 / 2 else 0) := by
  classical
  by_cases hb : r ∈ X.rows B m
  · have hs := (h.row_read ha hr).mp hb
    simp only [ite_eq_left hb,ite_eq_left hs]
    rw [h.affineAt_eq ha hr _ _ (fun x hx => h.coord_eq hx)]
  · have hs : r ∉ X.rows S m := fun hs => hb ((h.row_read ha hr).mpr hs)
    simp only [ite_eq_right hb,ite_eq_right hs]

end SigmaModel.ExpRegion.ReadContext
