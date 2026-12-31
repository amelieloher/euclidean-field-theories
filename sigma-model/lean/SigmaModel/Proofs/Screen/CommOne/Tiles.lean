module

public import SigmaModel.Proofs.Screen.CommOne.Geometry

/-!
# Retained tiles at successive scales (L6044)
Each retained top tile is subdivided into whole smaller tiles down to single sites.
-/

public section

namespace SigmaModel.ScreenCommOne

noncomputable section

/-- A nested partition of a selected union of top tiles. -/
structure TileHierarchy {t w : ℕ} (X : Finset (Site t w)) (a : Site t w) (L J : ℕ)
    (U : Finset (Site t w)) where
  tiles : ℕ → Finset (Finset (Site t w))
  center : ℕ → Finset (Site t w) → Site t w
  parent : ℕ → Finset (Site t w) → Finset (Site t w)
  valid : ∀ d ≤ J, tiles d ⊆ screenTiles X a (L ^ (J - d))
  subset : ∀ d ≤ J, ∀ D ∈ tiles d, D ⊆ U
  center_mem : ∀ d ≤ J, ∀ D ∈ tiles d, center d D ∈ D
  cover : ∀ d ≤ J, (tiles d).biUnion id = U
  disjoint : ∀ d ≤ J, (↑(tiles d) : Set (Finset (Site t w))).PairwiseDisjoint id
  parent_mem : ∀ d < J, ∀ D ∈ tiles (d + 1), parent d D ∈ tiles d
  parent_subset : ∀ d < J, ∀ D ∈ tiles (d + 1), D ⊆ parent d D
  bottom : ∀ D ∈ tiles J, ∀ x ∈ D, center J D = x

private theorem cell_of_selected {t w L J k : ℕ} {a : Site t w} {U : Finset (Site t w)}
    {d : ℕ} (hL : 2 ≤ L) (hJk : J ≤ k) (hb : IsScreenBox t w (L ^ k))
    {D : Finset (Site t w)}
    (hD : D ∈ (screenTiles (square a (L ^ k)) a (L ^ (J - d))).filter (· ⊆ U))
    {x : Site t w} (hx : x ∈ D) : costCell a (L ^ (J - d)) x = D := by
  have P := (CostLevelPartition.proof L t w (L ^ k) k hL hb.1 dvd_rfl
    (hb.2.1.imp_right (by omega)) (hb.2.2.imp_right (by omega)) a).1
  obtain ⟨hD', _⟩ := Finset.mem_filter.mp hD
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hD'
  exact (P _ ((Nat.sub_le J d).trans hJk) z hz).2.2.2 x hx

/-- Construct the hierarchy on a selected union of whole top cells. -/
theorem hierarchy_exists {t w L J k : ℕ} (hL : 2 ≤ L) (hJk : J ≤ k)
    (hb : IsScreenBox t w (L ^ k)) (a : Site t w) (U : Finset (Site t w))
    (hUX : U ⊆ square a (L ^ k)) (hU : ∀ x ∈ U, costCell a (L ^ J) x ⊆ U) :
    Nonempty (TileHierarchy (square a (L ^ k)) a L J U) := by
  classical
  let X := square a (L ^ k)
  let T (d : ℕ) := (screenTiles X a (L ^ (J - d))).filter (· ⊆ U)
  have hL0 : 0 < L := by omega
  have hpart := (CostLevelPartition.proof L t w (L ^ k) k hL hb.1 dvd_rfl
    (hb.2.1.imp_right (by omega)) (hb.2.2.imp_right (by omega)) a).1
  have hfilter (d : ℕ) (D : Finset (Site t w)) (hD : D ∈ T d) :
      D ∈ screenTiles X a (L ^ (J-d)) ∧ D ⊆ U := Finset.mem_filter.mp hD
  have hcell (d : ℕ) (x : Site t w) (hx : x ∈ U) :
      costCell a (L ^ (J-d)) x ∈ T d := by
    have hj := (Nat.sub_le J d).trans hJk
    have h := hpart (J-d) hj x (hUX hx)
    refine Finset.mem_filter.mpr ⟨h.2.2.1, fun y hy => ?_⟩
    have hp := cell_parent_eq hb (pow_pos hL0 (J-d)) (pow_dvd_pow L hj)
      (pow_dvd_pow L (Nat.sub_le J d)) (hUX hx) hy
    have hm := (hpart J hJk y (h.2.1 hy)).1
    rw [hp] at hm
    exact hU x hx hm
  have hcover (d : ℕ) : (T d).biUnion id = U := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨D, hD, hx⟩
      exact (hfilter d D hD).2 hx
    · intro hx
      exact ⟨_, hcell d x hx, (hpart (J-d) ((Nat.sub_le _ _).trans hJk) x (hUX hx)).1⟩
  have hdisj (d : ℕ) : (↑(T d) : Set (Finset (Site t w))).PairwiseDisjoint id := by
    intro D hD E hE hne
    exact Finset.disjoint_left.mpr fun x hx hy => hne
      ((cell_of_selected hL hJk hb hD hx).symm.trans (cell_of_selected hL hJk hb hE hy))
  have hex (d : ℕ) (D : Finset (Site t w)) (hD : D ∈ T d) : D.Nonempty := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hfilter d D hD).1
    exact ⟨z, (hpart (J-d) ((Nat.sub_le _ _).trans hJk) z hz).1⟩
  let y (d : ℕ) (D : Finset (Site t w)) :=
    if h : D.Nonempty then Classical.choose h else a
  have hy (d : ℕ) (D : Finset (Site t w)) (hD : D ∈ T d) : y d D ∈ D := by
    dsimp only [y]
    rw [dite_eq_left (hex d D hD)]
    exact Classical.choose_spec (hex d D hD)
  let P (d : ℕ) (D : Finset (Site t w)) := costCell a (L ^ (J - d)) (y (d + 1) D)
  have hsub (d : ℕ) (D : Finset (Site t w)) (hD : D ∈ T d) : D ⊆ U :=
    (hfilter d D hD).2
  have hp (d : ℕ) (D : Finset (Site t w)) (hD : D ∈ T (d+1)) :
      P d D ∈ T d := by
    have hcy := hy (d+1) D hD
    have hyU := hsub (d+1) D hD hcy
    exact hcell d _ hyU
  refine ⟨⟨T, y, P, fun d _ D hD => (hfilter d D hD).1,
    fun d _ => hsub d, fun d _ => hy d, fun d _ => hcover d,
    fun d _ => hdisj d, fun d _ => hp d, ?_, ?_⟩⟩
  · intro d hd D hD x hx
    have hcy := hy (d+1) D hD
    have hcyX := hUX (hsub (d+1) D hD hcy)
    have he := cell_of_selected hL hJk hb hD hcy
    have hx' : x ∈ costCell a (L ^ (J - (d+1))) (y (d+1) D) := he.symm ▸ hx
    have he' := cell_parent_eq hb (pow_pos hL0 (J - (d+1)))
      (pow_dvd_pow L ((Nat.sub_le J _).trans hJk))
      (pow_dvd_pow L (by omega : J - (d+1) ≤ J - d)) hcyX hx'
    change x ∈ costCell a (L ^ (J-d)) (y (d+1) D)
    rw [← he']
    exact (hpart (J-d) ((Nat.sub_le _ _).trans hJk) x (hUX (hsub (d+1) D hD hx))).1
  · intro D hD x hx
    have hcy := hy J D hD
    have he := cell_of_selected hL hJk hb hD hx
    rw [Nat.sub_self, pow_zero, cell_one hb (hUX (hsub J D hD hx))] at he
    exact Finset.mem_singleton.mp (he ▸ hcy)

namespace TileHierarchy

variable {t w L J : ℕ} {a : Site t w} {X U : Finset (Site t w)}
    (H : TileHierarchy X a L J U)

/-- Each site of the retained union lies in a unique cell at every scale. -/
theorem unique_tile (d : ℕ) (hd : d ≤ J) {x : Site t w} (hx : x ∈ U) :
    ∃! D, D ∈ H.tiles d ∧ x ∈ D := by
  rw [← H.cover d hd] at hx
  obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hx
  refine ⟨D, ⟨hD, hxD⟩, fun E hE => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (H.disjoint d hd hE.1 hD hne) hE.2 hxD

/-- The finite sum of the tile areas equals the retained area. -/
theorem sum_card (d : ℕ) (hd : d ≤ J) :
    ∑ D ∈ H.tiles d, (D.card : ℝ) = U.card := by
  exact_mod_cast (Finset.card_biUnion (H.disjoint d hd)).symm.trans
    (congrArg Finset.card (H.cover d hd))

/-- Both successive centres lie in the parent tile. -/
theorem center_dist (d : ℕ) (hd : d < J) (D : Finset (Site t w))
    (hD : D ∈ H.tiles (d + 1)) :
    screenProfileAt (fun z => ‖z‖) (H.center (d+1) D) (H.center d (H.parent d D)) ≤
      2 * (L ^ (J - d) : ℕ) := by
  have hp := H.parent_mem d hd D hD
  have htile := H.valid d hd.le hp
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp htile
  have h₁ := H.parent_subset d hd D hD (H.center_mem (d+1) (by omega) D hD)
  have h₂ := H.center_mem d hd.le _ hp
  have h₁' : H.center (d+1) D ∈ costCell a (L ^ (J-d)) x := by rw [he]; exact h₁
  have h₂' : H.center d (H.parent d D) ∈ costCell a (L ^ (J-d)) x := by rw [he]; exact h₂
  exact square_profile_dist_le h₁' h₂'

end TileHierarchy
end
end SigmaModel.ScreenCommOne

