module

public import SigmaModel.Proofs.Drift.MapRegularity.CorrectionDiagrams
public import SigmaModel.Proofs.Drift.MapRegularity.WickLayout

/-!
# Wick diagram values for `DriftMapRegularity`

L2257–2270, L2300 and L2343–2346. The polynomial weight of a diagram
is represented as a product of kernels over its occurrence graph.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

noncomputable section

variable {S U J X Y G : Type} {d m : ℕ} [LinearOrder S] [Fintype U]
  {D N : Finset S} {allowed : Finpartition N → Prop} [DecidablePred allowed]

def FixedWickChoices.graph {A : WickLayout J d U S}
    (s : FixedWickChoices (m := m) D N allowed) (anchor : U) (root : G → U) (group : U → G)
    (hc : DiagramConnected (wickGraphSrc root group (A.position ∘ s.legSlot)
      (fun p => A.position (s.endpoints p).1))
      (wickGraphDst (fun p => A.position (s.endpoints p).2))) :
    DiagramShape m :=
  DiagramShape.ofFinite
    (WickEdges.src anchor root group (A.position ∘ s.legSlot)
      (fun p => A.position (s.endpoints p).1))
    (WickEdges.dst anchor (fun p => A.position (s.endpoints p).2))
    (wick_edges_connected anchor root group _ _ _ hc)

def FixedWickChoices.kernels [DecidableEq Y] (s : FixedWickChoices (m := m) D N allowed)
    (A : WickLayout J d U S) (root : G → U) (group : U → G)
    (dist : Y → Y → ℝ) (a : ℝ) (site : Y × J → X) (coeff : ℝ → (U → Y) → ℝ)
    (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ) (w : Fin m → Amb d) :
    Fin (Fintype.card (WickEdges U (Fin m) s.Pairs)) → ℝ →
      (Fin (Fintype.card U) ⊕ Fin m → Y) → ℝ :=
  reindexEdges fun e u x =>
    WickEdges.weight root group (A.position ∘ s.legSlot)
      (fun p => A.position (s.endpoints p).1) (fun p => A.position (s.endpoints p).2)
      dist a coeff (fun i t => A.leg site (P t) (s.legSlot i) (w i))
      (fun p t => A.contraction site (C t) (s.endpoints p).1 (s.endpoints p).2) u x e

omit [Fintype U] in
private theorem contracted_part_fine {A : WickLayout J d U S}
    (s : FixedWickChoices (m := m) D N allowed) (hN : ∀ i ∈ N, (A.offset i).isLeft)
    (p : s.Pairs) :
    (A.offset (s.endpoints p).1).isLeft ∧ (A.offset (s.endpoints p).2).isLeft := by
  have h : p.val.Nonempty := card_pos.mp (by rw [s.pair_card p]; decide)
  have hsub : p.val ⊆ N := s.2.1.val.le p.property
  exact ⟨hN _ (hsub (min'_mem _ h)), hN _ (hsub (max'_mem _ h))⟩

omit [LinearOrder S] [Fintype U] in
theorem WickLayout.contraction_eq (A : WickLayout J d U S)
    (site : Y × J → X) (C : Matrix X X ℝ) (base : X) (z : U → Y) (i j : S)
    (hi : (A.offset i).isLeft) (hj : (A.offset j).isLeft) :
    A.contraction site C i j (z (A.position i)) (z (A.position j)) =
      tangentCovariance d C (A.index site z base i) (A.index site z base j) := by
  unfold WickLayout.contraction WickLayout.index WickLayout.coordinate
  cases h : A.offset i <;> cases h' : A.offset j <;>
    simp_all only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, Sum.elim_inl,
      tangentCovariance, id_eq]

theorem fixed_shape_value [DecidableEq U] [Fintype Y] [DecidableEq Y]
    (s : FixedWickChoices (m := m) D N allowed) (A : WickLayout J d U S)
    (hN : ∀ i ∈ N, (A.offset i).isLeft) (anchor : U) (root : G → U) (group : U → G)
    (hc : DiagramConnected (wickGraphSrc root group (A.position ∘ s.legSlot)
      (fun p => A.position (s.endpoints p).1))
      (wickGraphDst (fun p => A.position (s.endpoints p).2)))
    (dist : Y → Y → ℝ) (a : ℝ) (site : Y × J → X) (base : X) (coeff : ℝ → (U → Y) → ℝ)
    (P : ℝ → Matrix X Y ℝ) (C : ℝ → Matrix X X ℝ) (I : Fin m → Y) (w : Fin m → Amb d)
    (u : ℝ) :
    (s.graph (A := A) anchor root group hc).sumValue I
        (s.kernels A root group dist a site coeff P C w) u =
      ∑ z : U → Y, coeff u z *
        (∏ i, slotMean (P u) (A.coordinate site z (s.legSlot i)) (Pi.single (I i) (w i))) *
        ∏ p : s.Pairs, tangentCovariance d (C u)
          (A.index site z base (s.endpoints p).1) (A.index site z base (s.endpoints p).2) := by
  classical
  unfold FixedWickChoices.graph FixedWickChoices.kernels
  rw [reindex_sumValue]
  apply sum_congr rfl
  intro z _
  rw [wick_edge_product]
  change coeff u z * _ * _ = _
  congr 1
  · congr 1
    exact prod_congr rfl fun i _ => (A.leg_eq site (P u) z (s.legSlot i) (I i) (w i)).symm
  · apply prod_congr rfl
    intro p _
    obtain ⟨hl, hr⟩ := contracted_part_fine s hN p
    exact A.contraction_eq site (C u) base z _ _ hl hr

end

end SigmaModel.DriftMapRegularity


