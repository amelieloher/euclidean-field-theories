module

public import SigmaModel.Proofs.Drift.MapFolding.FixedPairShapes
public import SigmaModel.Proofs.Drift.MapFolding.PairOrder
public import SigmaModel.Proofs.Drift.MapFolding.LeadingDiagrams

/-!
# Ordered covariance endpoints in the centered diagrams

L2435. All labels of the first vertex precede the labels of the second.
A covariance joining the vertices therefore reads the relative shift
with the orientation used by the rooted lift reconstruction.
-/

public section

open Finset

namespace SigmaModel.DriftMapFold

@[expose] def pairLeftLabels (n l : ℕ) : Finset (Fin n ⊕ Fin l) :=
  univ.map Function.Embedding.inl

@[expose] def pairRightLabels (n l : ℕ) : Finset (Fin n ⊕ Fin l) :=
  univ.map Function.Embedding.inr

abbrev ConnectedShape (n l m : ℕ) :=
  @PairShape (Fin n ⊕ Fin l) (pairLabelOrder n l).toDecidableEq
    (pairLeftLabels n l) (pairRightLabels n l) m

private theorem leftLabels_inl {n l : ℕ} {j : Fin n ⊕ Fin l}
    (h : j ∈ pairLeftLabels n l) : j.isLeft := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp h
  rfl

private theorem rightLabels_inr {n l : ℕ} {j : Fin n ⊕ Fin l}
    (h : j ∈ pairRightLabels n l) : j.isRight := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp h
  rfl

theorem pair_labels_order {n l : ℕ} (i j : Fin n ⊕ Fin l)
    (hi : i ∈ pairLeftLabels n l) (hj : j ∈ pairRightLabels n l) :
    @LT.lt (Fin n ⊕ Fin l) (pairLabelOrder n l).toLT i j := by
  obtain ⟨a, _, rfl⟩ := mem_map.mp hi
  obtain ⟨b, _, rfl⟩ := mem_map.mp hj
  change (finSumFinEquiv (Sum.inl a) : Fin (n + l)) < finSumFinEquiv (Sum.inr b)
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
    Fin.val_castAdd, Fin.val_natAdd]
  omega

@[expose] noncomputable def connectedLeft {n l m : ℕ} (s : ConnectedShape n l m)
    (b : s.2.2.1.val.parts) : Fin n ⊕ Fin l :=
  letI := pairLabelOrder n l
  pairingLeft s.2.2.1.val b

@[expose] noncomputable def connectedRight {n l m : ℕ} (s : ConnectedShape n l m)
    (b : s.2.2.1.val.parts) : Fin n ⊕ Fin l :=
  letI := pairLabelOrder n l
  pairingRight s.2.2.1.val b

theorem connected_orientation {n l m : ℕ} (s : ConnectedShape n l m)
    (b : s.2.2.1.val.parts) :
    (connectedLeft s b).isRight = true → (connectedRight s b).isRight = true := by
  intro h
  let o := pairLabelOrder n l
  have hl : @LE.le _ o.toLE (connectedLeft s b) (connectedRight s b) :=
    @min'_le_max' _ o b.val (s.2.2.1.val.nonempty_of_mem_parts b.property)
  cases hi : connectedLeft s b <;> cases hj : connectedRight s b
  · simp [hi] at h
  · rfl
  · exfalso
    have he := pair_labels_order (connectedRight s b) (connectedLeft s b)
      (by rw [hj]; simp [pairLeftLabels]) (by rw [hi]; simp [pairRightLabels])
    exact (@not_lt_of_ge _ o.toPreorder _ _ hl) he
  · rfl

theorem connected_has_cross {n l m : ℕ} (s : ConnectedShape n l m) :
    ∃ b : s.2.2.1.val.parts,
      (connectedLeft s b).isRight = false ∧ (connectedRight s b).isRight = true := by
  let o := pairLabelOrder n l
  obtain ⟨b, h₁, h₂⟩ := @exists_joining_endpoints _ o _ _
    (fun i hi j hj => pair_labels_order i j
      (mem_powerset.mp s.1.property hi) (mem_powerset.mp s.2.1.property hj))
    s.2.2.1.val s.2.2.1.property.1 s.2.2.1.property.2
  have ha := leftLabels_inl (mem_powerset.mp s.1.property h₁)
  have hb := rightLabels_inr (mem_powerset.mp s.2.1.property h₂)
  exact ⟨b, by
    change (connectedLeft s b).isLeft = true at ha
    cases h : connectedLeft s b <;> simp_all, hb⟩

end SigmaModel.DriftMapFold
