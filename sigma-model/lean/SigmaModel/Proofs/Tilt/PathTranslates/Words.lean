module

public import SigmaModel.Defs.Hist.Words

/-!
# Relabelling of test labels for `TiltPathTranslates` (P2:L5565–5573, L5703–5711)

A permutation of the labels which translates all patches by one bijection of the blocks
preserves adjacency, neighbourhoods and connected sets of labels.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.TiltPathTranslates

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} {block : X → B} {obsBlock : Y → B}
  (rules : J → MoveRule X Y B block obsBlock n) (e : Equiv.Perm J) (t : B ≃ B)

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem adjacent_relabel (h : ∀ j, (rules (e j)).patch = (rules j).patch.map t.toEmbedding)
    (j k : J) : adjacent rules (e j) (e k) ↔ adjacent rules j k := by
  unfold adjacent
  rw [h, h, ← Finset.map_inter, Ne, Ne, Finset.map_eq_empty]

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem neighbours_relabel (h : ∀ j, (rules (e j)).patch = (rules j).patch.map t.toEmbedding)
    (j : J) : neighbours rules (e j) = (neighbours rules j).map e.toEmbedding := by
  ext k
  obtain ⟨k, rfl⟩ := e.surjective k
  change e k ∈ neighbours rules (e j) ↔ e.toEmbedding k ∈ _
  rw [show e k = e.toEmbedding k from rfl, Finset.mem_map' e.toEmbedding]
  unfold neighbours
  simp only [Finset.mem_insert, Finset.mem_filter_univ, Equiv.coe_toEmbedding,
    e.injective.eq_iff, adjacent_relabel rules e t h]

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem connected_relabel (h : ∀ j, (rules (e j)).patch = (rules j).patch.map t.toEmbedding)
    {A : Finset J} (hA : connected rules A) : connected rules (A.map e.toEmbedding) := by
  refine ⟨hA.1.map, fun j' hj' k' hk' => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hj'
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hk'
  refine Relation.ReflTransGen.lift e (fun a b hab => ?_) j k (hA.2 j hj k hk)
  refine ⟨Finset.mem_map_of_mem e.toEmbedding hab.1,
    Finset.mem_map_of_mem e.toEmbedding hab.2.1, ?_⟩
  unfold squareAdjacent
  rw [neighbours_relabel rules e t h, neighbours_relabel rules e t h, ← Finset.map_inter]
  exact Finset.Nonempty.map hab.2.2

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem neighbourhood_relabel
    (h : ∀ j, (rules (e j)).patch = (rules j).patch.map t.toEmbedding) (A : Finset J) :
    Hist.neighbourhood rules (A.map e.toEmbedding) =
      (Hist.neighbourhood rules A).map e.toEmbedding := by
  unfold Hist.neighbourhood
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hk⟩
    change k ∈ neighbours rules (e a) at hk
    rw [neighbours_relabel rules e t h] at hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hk
    exact ⟨c, ⟨a, ha, hc⟩, rfl⟩
  · rintro ⟨c, ⟨a, ha, hc⟩, rfl⟩
    refine ⟨e a, ⟨a, ha, rfl⟩, ?_⟩
    rw [neighbours_relabel rules e t h]
    exact Finset.mem_map_of_mem _ hc

end SigmaModel.TiltPathTranslates
