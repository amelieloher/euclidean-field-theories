module

public import SigmaModel.Statements.Stiff.MatchedParts
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Hist.MatchedIncrement.Geometry

/-!
# Geometry for `ClusterIncrement` (P2:L2833–2841)

The fields between two changes of components: they are the second field over a set `S` of blocks
and the first one elsewhere. If `S` is closed under adjacency inside the set `N` of changed blocks,
these fields stay in the chart. A match carries such sets to such sets, and every nonempty one
splits off a connected component with a closed remainder.
-/

public section

namespace SigmaModel.ClusterIncrement

open SigmaModel.Compact

/-- The field equal to `q₁` over the blocks in `S` and to `q₀` elsewhere. -/
@[expose] def mix {X Y : Type*} [DecidableEq Y] {n : ℕ} (index : X → Y) (S : Finset Y)
    (q₀ q₁ : Config X n) : Config X n :=
  fun x => if index x ∈ S then q₁ x else q₀ x

/-- The ends of a fine bond lie in the same block or in adjacent blocks. -/
theorem index_bond_dist (g : Grid) (hg : g.Legal) (e : Bond g.fine) :
    siteDist (g.index e.1) (g.index e.tip) ≤ 1 := by
  unfold Bond.tip
  rcases CompactMargins.index_step g hg e.1 e.2 with h | h
  · rw [h, (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl]
    exact Nat.zero_le 1
  · rw [h]
    exact Bg.PathGeometry.dist_step_le (g.index e.1, e.2)

/-- Every block of a legal grid has a fine site. -/
theorem block_nonempty (g : Grid) (hg : g.Legal) (Y : g.Y) : ∃ x : g.X, g.index x = Y := by
  have hw (j : ℕ) : 0 < g.width j := by
    have := hg.2.1
    unfold Grid.width
    omega
  obtain ⟨ha, hai⟩ := CompactMargins.axis_in_block g hg Y.1 0 (hw _)
  obtain ⟨hb, hbi⟩ := CompactMargins.axis_in_block g hg Y.2 0 (hw _)
  refine ⟨(((axisStart g.L g.remainder Y.1.val + 0 : ℕ) : ZMod g.fine),
    ((axisStart g.L g.remainder Y.2.val + 0 : ℕ) : ZMod g.fine)), ?_⟩
  unfold Grid.index
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb, hai, hbi]
  simp

/-- A mixed field over a set closed under adjacency in the changed set stays in the chart. -/
theorem mix_mem_chart {n : ℕ} {g : Grid} (hg : g.Legal) {τ : ℝ} {q₀ q₁ : Config g.X n}
    (h₀ : q₀ ∈ chart τ) (h₁ : q₁ ∈ chart τ) (N S : Finset g.Y)
    (hS : ∀ U ∈ S, ∀ W ∈ N, siteDist U W ≤ 1 → W ∈ S)
    (hag : ∀ x, g.index x ∉ N → q₁ x = q₀ x) : mix g.index S q₀ q₁ ∈ chart τ := by
  intro e
  have hd := index_bond_dist g hg e
  have key (x y : g.X) (hxy : siteDist (g.index x) (g.index y) ≤ 1) (hx : g.index x ∈ S)
      (hy : g.index y ∉ S) : q₁ y = q₀ y :=
    hag y fun hN => hy (hS _ hx _ hN hxy)
  change ‖(mix g.index S q₀ q₁ e.1 : Amb n) - (mix g.index S q₀ q₁ e.tip : Amb n)‖ < τ
  unfold mix
  by_cases ha : g.index e.1 ∈ S <;> by_cases hb : g.index e.tip ∈ S
  · rw [ite_eq_left ha, ite_eq_left hb]
    exact h₁ e
  · rw [ite_eq_left ha, ite_eq_right hb, ← key _ _ hd ha hb]
    exact h₁ e
  · rw [ite_eq_right ha, ite_eq_left hb,
      ← key _ _ (by rwa [Bg.PathGeometry.dist_comm]) hb ha]
    exact h₁ e
  · rw [ite_eq_right ha, ite_eq_right hb]
    exact h₀ e

/-- A match carries sets closed under adjacency in the changed set to such sets. -/
theorem closed_image {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {s r : ℕ} (m : Match A A' s) (hr : r + 1 ≤ s)
    (S : Finset (Site R R)) (hSN : S ⊆ neighbourhood A r)
    (hS : ∀ U ∈ S, ∀ W ∈ neighbourhood A r, siteDist U W ≤ 1 → W ∈ S) :
    ∀ U ∈ S.image (HistoryMatchedIncrement.siteMap m), ∀ W ∈ neighbourhood A' r,
      siteDist U W ≤ 1 → W ∈ S.image (HistoryMatchedIncrement.siteMap m) := by
  intro U hU W hW hd
  have hrs : r ≤ s := by omega
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
  rw [← HistoryMatchedIncrement.image_nbhd m hrs] at hW
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hW
  refine Finset.mem_image_of_mem _ (hS u hu w hw ?_)
  have hus := nbhd_mono hrs (hSN hu)
  have hws := nbhd_mono hrs hw
  rw [HistoryMatchedIncrement.siteMap_coe m ⟨u, hus⟩,
    HistoryMatchedIncrement.siteMap_coe m ⟨w, hws⟩, Bg.PathGeometry.dist_comm] at hd
  have h := HistoryMatchedIncrement.match_dist_le_symm m hr (m.equiv ⟨u, hus⟩)
    (m.equiv ⟨w, hws⟩) (match_nbhd m hrs _ (hSN hu)) hd
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  rwa [Bg.PathGeometry.dist_comm]

/-- A nonempty set of blocks closed under adjacency in `N` has a connected component whose
removal leaves a closed set. -/
theorem split_component {R : ℕ} (N S : Finset (Site R R)) (hne : S.Nonempty)
    (hS : ∀ U ∈ S, ∀ W ∈ N, siteDist U W ≤ 1 → W ∈ S) :
    ∃ C : Finset (Site R R), C.Nonempty ∧ C ⊆ S ∧ BlockConnected C ∧
      ∀ U ∈ S \ C, ∀ W ∈ N, siteDist U W ≤ 1 → W ∈ S \ C := by
  classical
  obtain ⟨Y, hY⟩ := hne
  let a : Site R R → Site R R → Prop := fun U W => W ∈ S ∧ siteDist U W ≤ 1
  let C := S.filter fun Z => Relation.ReflTransGen a Y Z
  have hmem (Z) : Z ∈ C ↔ Z ∈ S ∧ Relation.ReflTransGen a Y Z := Finset.mem_filter
  have hYC : Y ∈ C := (hmem Y).mpr ⟨hY, .refl⟩
  let c : Site R R → Site R R → Prop := fun U W => W ∈ C ∧ siteDist U W ≤ 1
  have hpath (Z) (hZ : Relation.ReflTransGen a Y Z) :
      Relation.ReflTransGen c Y Z ∧ Relation.ReflTransGen c Z Y ∧ Z ∈ C := by
    induction hZ with
    | refl => exact ⟨.refl, .refl, hYC⟩
    | @tail U W hU hUW ih =>
      have hWC : W ∈ C := (hmem W).mpr ⟨hUW.1, hU.tail hUW⟩
      have hback : c W U := ⟨ih.2.2, by rw [Bg.PathGeometry.dist_comm]; exact hUW.2⟩
      exact ⟨ih.1.tail ⟨hWC, hUW.2⟩, ih.2.1.head hback, hWC⟩
  refine ⟨C, ⟨Y, hYC⟩, Finset.filter_subset _ _, ?_, ?_⟩
  · intro Z₁ h₁ Z₂ h₂
    exact (hpath Z₁ ((hmem Z₁).mp h₁).2).2.1.trans (hpath Z₂ ((hmem Z₂).mp h₂).2).1
  · intro U hU W hW hd
    obtain ⟨hUS, hUC⟩ := Finset.mem_sdiff.mp hU
    refine Finset.mem_sdiff.mpr ⟨hS U hUS W hW hd, fun hWC => hUC ?_⟩
    exact (hmem U).mpr ⟨hUS, ((hmem W).mp hWC).2.tail
      ⟨hUS, by rw [Bg.PathGeometry.dist_comm]; exact hd⟩⟩

end SigmaModel.ClusterIncrement
