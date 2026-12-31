module

public import SigmaModel.Proofs.Obs.Loads.Cover
public import SigmaModel.Proofs.Bg.Polymer.Count.Tour

/-!
# Load bounds for walks meeting the wider support (L1621–L1625)

A tour of the connected raw block set gives a chain of centres. The load estimate
for a fixed-radius neighbourhood of such a chain then costs at most a constant per block.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem load_connected_near (K M : ℕ) (hM : 0 < M)
    (H : SimpleGraph G) (hH : ∀ x y, H.Adj x y → T.graphDist x y ≤ K * M)
    (P S : Finset G) (hP : P.Nonempty) (hconn : (H.induce (P : Set G)).Connected)
    (hS : ∀ x ∈ S, ∃ y ∈ P, T.graphDist y x ≤ K * M) :
    T.load M S ≤ (2 * (ObsLoads.meshCost K + K + 1)) * P.card := by
  obtain ⟨o, ho⟩ := hP
  obtain ⟨p, hp, hs⟩ := Bg.SupportTour.proof H P o ho hconn
  have hstep (i : ℕ) : T.graphDist (p.getVert i) (p.getVert (i + 1)) ≤ K * M := by
    by_cases hi : i < p.length
    · exact hH _ _ (p.adj_getVert_succ hi)
    · rw [p.getVert_of_length_le (by omega : p.length ≤ i),
        p.getVert_of_length_le (by omega : p.length ≤ i + 1), ObsLoads.graphDist_self]
      exact Nat.zero_le _
  have hcover (x : G) (hx : x ∈ S) : ∃ j ≤ p.length,
      T.graphDist (p.getVert j) x ≤ K * M := by
    obtain ⟨y, hy, hxy⟩ := hS x hx
    have hym : y ∈ p.support := by simpa [← hs] using hy
    obtain ⟨j, hj, hj'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hym
    exact ⟨j, hj', hj.symm ▸ hxy⟩
  refine (ObsLoads.load_le_of_centres T K M hM S p.getVert p.length hstep hcover).trans ?_
  rw [hp]
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨o, ho⟩
  calc
    _ ≤ (ObsLoads.meshCost K + K + 1) * (2 * P.card) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end SigmaModel.ResidualWalks
