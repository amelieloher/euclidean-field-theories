module

public import SigmaModel.Proofs.Drift.MapFolding.PairEndpoints
public import SigmaModel.Proofs.Drift.MapFolding.MomentEdges
public import SigmaModel.Proofs.Drift.MapFolding.SlotPair

/-!
# Connected Wick diagrams for the pair of Gaussian vertices

L2435–L2438. The chosen joining edge determines the second anchor.
The same labelled noise and outer factors occur on both lattices.
-/

public section

open Finset
open scoped Matrix
open SigmaModel.Bg

namespace SigmaModel.DriftMapFold

@[expose] def pairSlot {d n l : ℕ} (J : Fin n → DriftVertexSlot d)
    (J' : Fin l → DriftVertexSlot d) : Fin n ⊕ Fin l → DriftVertexSlot d :=
  Sum.elim J J'

@[expose] noncomputable def pairNoiseLeft {d n l m : ℕ} (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d)
    (b : s.2.2.1.val.parts) : DiagramEndpoint :=
  slotEndpoint (connectedLeft s b).isRight (pairSlot J J' (connectedLeft s b))

@[expose] noncomputable def pairNoiseRight {d n l m : ℕ} (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d)
    (b : s.2.2.1.val.parts) : DiagramEndpoint :=
  slotEndpoint (connectedRight s b).isRight (pairSlot J J' (connectedRight s b))

@[expose] noncomputable def pairExternal {d n l m : ℕ} (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d)
    (w : Fin m → Amb d) (i : Fin m) : DiagramExternalEndpoint :=
  slotExternal (s.2.2.2 i).val.isRight (pairSlot J J' (s.2.2.2 i).val) (w i)

@[expose] def pairMask {d n l m : ℕ} (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d) : Prop :=
  (∀ j ∈ s.1.val, (pairSlot J J' j).isLeft) ∧
  (∀ j ∈ s.2.1.val, (pairSlot J J' j).isLeft) ∧
  ((pairLeftLabels n l \ s.1.val) ∪ (pairRightLabels n l \ s.2.1.val)).card = m

open Classical in
@[expose] noncomputable def pairSpinWeight {d n l m : ℕ} (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d) : ℝ :=
  if pairMask s J J' then ∏ b : s.2.2.1.val.parts,
    if slotCoordinate (pairSlot J J' (connectedLeft s b)) =
      slotCoordinate (pairSlot J J' (connectedRight s b)) then 1 else 0
  else 0

theorem pair_orientation {d n l m : ℕ} (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d)
    (b : s.2.2.1.val.parts) :
    (pairNoiseLeft s J J' b).second = true → (pairNoiseRight s J J' b).second = true :=
  connected_orientation s b

open Classical in
noncomputable def pairJoin {n l m : ℕ} (s : ConnectedShape n l m) :
    s.2.2.1.val.parts := (connected_has_cross s).choose

theorem pairJoin_cross {n l m : ℕ} (s : ConnectedShape n l m) :
    (connectedLeft s (pairJoin s)).isRight = false ∧
      (connectedRight s (pairJoin s)).isRight = true :=
  (connected_has_cross s).choose_spec

open Classical in
theorem pair_spin_weight_bound {d n l m : ℕ} (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d) :
    |pairSpinWeight s J J'| ≤ 1 := by
  unfold pairSpinWeight
  split_ifs
  · rw [abs_of_nonneg (prod_nonneg fun b _ => by split <;> norm_num)]
    exact prod_le_one₀ (fun _ _ => by split <;> norm_num)
      (fun _ _ => by split <;> norm_num)
  · simp

open Classical in
theorem pair_shape_product {d n l m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y) (C : X → X → ℝ) (K : X → Y → ℝ)
    (s : ConnectedShape n l m) (J : Fin n → DriftVertexSlot d)
    (J' : Fin l → DriftVertexSlot d) (a t : Y)
    (I : Fin m → Y) (w : Fin m → Amb d) (fallback : X × Fin d) :
    let A : ActionMonomial d X Y := ⟨n, projectedSlot g P Q a ∘ J, 1⟩
    let B : ActionMonomial d X Y := ⟨l, projectedSlot g P Q (a + t) ∘ J', 1⟩
    let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then C x.1 y.1 else 0
    (if s.1.val ⊆ A.noiseLeft B ∧ s.2.1.val ⊆ A.noiseRight B ∧
        ((pairLeftLabels n l \ s.1.val) ∪ (pairRightLabels n l \ s.2.1.val)).card = m then
      (∏ b : s.2.2.1.val.parts,
        S (A.noisePair B fallback (connectedLeft s b))
          (A.noisePair B fallback (connectedRight s b))) *
          ∏ i, A.meanPair B K (s.2.2.2 i).val (Pi.single (I i) (w i))
      else 0) = pairSpinWeight s J J' *
      ((∏ b : s.2.2.1.val.parts, finiteCovarianceEdge g P Q C a t
          (pairNoiseLeft s J J' b) (pairNoiseRight s J J' b)) *
        ∏ i, finiteExternalEdge g P Q K a t (I i) (pairExternal s J J' w i)) := by
  classical
  intro A B S
  have hleft (j : Fin n ⊕ Fin l) (hj : j ∈ s.1.val) :
      j ∈ A.noiseLeft B ↔ (pairSlot J J' j).isLeft := by
    have h := mem_powerset.mp s.1.property hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    cases hi : J i <;>
      simp [A, ActionMonomial.noiseLeft, ActionMonomial.noiseSlots, projectedSlot,
        Function.comp_apply, pairSlot, hi]
  have hright (j : Fin n ⊕ Fin l) (hj : j ∈ s.2.1.val) :
      j ∈ A.noiseRight B ↔ (pairSlot J J' j).isLeft := by
    have h := mem_powerset.mp s.2.1.property hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    cases hi : J' i <;>
      simp [B, ActionMonomial.noiseRight, ActionMonomial.noiseSlots, projectedSlot,
        Function.comp_apply, pairSlot, hi]
  have hm : (s.1.val ⊆ A.noiseLeft B ∧ s.2.1.val ⊆ A.noiseRight B ∧
      ((pairLeftLabels n l \ s.1.val) ∪ (pairRightLabels n l \ s.2.1.val)).card = m) ↔
        pairMask s J J' :=
    and_congr (forall₂_congr hleft) (and_congr (forall₂_congr hright) Iff.rfl)
  by_cases h : pairMask s J J'
  · rw [ite_eq_left (hm.mpr h), pairSpinWeight, ite_eq_left h]
    have hn (j : Fin n ⊕ Fin l) (hj : j ∈ s.1.val ∪ s.2.1.val) :
        (pairSlot J J' j).isLeft := by
      rcases mem_union.mp hj with hj | hj
      · exact h.1 j hj
      · exact h.2.1 j hj
    have hc (j : Fin n ⊕ Fin l) (hj : (pairSlot J J' j).isLeft) :
        A.noisePair B fallback j =
          (P.proj (g.mat *ᵥ Q.lift (diagramVertexPosition j.isRight a t) +
            driftVertexOffset (pairSlot J J' j)), slotCoordinate (pairSlot J J' j)) := by
      cases j with
      | inl i =>
        cases hi : J i <;>
          simp_all [A, ActionMonomial.noisePair, ActionMonomial.noiseCoord, projectedSlot,
            Function.comp_apply, pairSlot, driftVertexOffset, slotCoordinate,
            diagramVertexPosition]
      | inr i =>
        cases hi : J' i <;>
          simp_all [B, ActionMonomial.noisePair, ActionMonomial.noiseCoord, projectedSlot,
            Function.comp_apply, pairSlot, driftVertexOffset, slotCoordinate,
            diagramVertexPosition]
    have hnoise (b : s.2.2.1.val.parts) :
        S (A.noisePair B fallback (connectedLeft s b))
          (A.noisePair B fallback (connectedRight s b)) =
        (if slotCoordinate (pairSlot J J' (connectedLeft s b)) =
          slotCoordinate (pairSlot J J' (connectedRight s b)) then 1 else 0) *
        finiteCovarianceEdge g P Q C a t (pairNoiseLeft s J J' b)
          (pairNoiseRight s J J' b) := by
      have hs := s.2.2.1.val.subset b.property
      have hb := s.2.2.1.val.nonempty_of_mem_parts b.property
      have h₁ : connectedLeft s b ∈ s.1.val ∪ s.2.1.val :=
        hs (@min'_mem _ (pairLabelOrder n l) b.val hb)
      have h₂ : connectedRight s b ∈ s.1.val ∪ s.2.1.val :=
        hs (@max'_mem _ (pairLabelOrder n l) b.val hb)
      rw [hc _ (hn _ h₁), hc _ (hn _ h₂)]
      simp only [S, finiteCovarianceEdge, pairNoiseLeft, pairNoiseRight, slotEndpoint]
      split_ifs <;> simp
    have he (i : Fin m) :
        A.meanPair B K (s.2.2.2 i).val (Pi.single (I i) (w i)) =
          finiteExternalEdge g P Q K a t (I i) (pairExternal s J J' w i) := by
      cases hi : (s.2.2.2 i).val with
      | inl j =>
        have h' := projected_mean_edge g P Q K a t false J j (I i) (w i)
        dsimp only at h'
        rw [show diagramVertexPosition false a t = a from by simp [diagramVertexPosition]] at h'
        simpa only [A, ActionMonomial.meanPair, Sum.elim_inl, pairExternal, hi,
          pairSlot, Sum.isRight_inl] using h'
      | inr j =>
        have h' := projected_mean_edge g P Q K a t true J' j (I i) (w i)
        dsimp only at h'
        rw [show diagramVertexPosition true a t = a + t from by simp [diagramVertexPosition]] at h'
        simpa only [B, ActionMonomial.meanPair, Sum.elim_inr, pairExternal, hi,
          pairSlot, Sum.isRight_inr] using h'
    simp_rw [hnoise, he]
    rw [prod_mul_distrib, mul_assoc]
  · rw [ite_eq_right (mt hm.mp h), pairSpinWeight, ite_eq_right h, zero_mul]

end SigmaModel.DriftMapFold

