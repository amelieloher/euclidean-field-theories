module

public import SigmaModel.Statements.Moves.Matching
public import SigmaModel.Proofs.Pred.Poincare.GridCoordinates

/-!
# `CompactMovePatchLift` (P2:L973–978, L1769)

A fine site is a block together with one offset on each axis. Over a match of block patches, the
lift applies the block map and keeps each offset, or reverses it in its interval when the sign of
the axis is `-1`. Only the equality of the widths of matched intervals is used.
-/

public section

namespace SigmaModel

open Compact

namespace CompactMovePatchLift

/-- Fine sites over a set of blocks, as a block of the set and a pair of offsets. -/
private noncomputable def blockEquiv (g : Grid) (hg : g.Legal) (N : Finset g.Y) :
    (Σ Y : N, Fin (g.width Y.val.1.val) × Fin (g.width Y.val.2.val)) ≃
      {x : g.X // g.index x ∈ N} :=
  (Equiv.subtypeSigmaEquiv
    (fun Y : g.Y => Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) (· ∈ N)).symm.trans
    ((Pred.Poincare.torusEquiv g hg).subtypeEquiv fun p => by
      rw [Pred.Poincare.torusEquiv_apply,
        Pred.Poincare.torusPoint_index g hg p.1 p.2.1.isLt p.2.2.isLt])

private theorem blockEquiv_val (g : Grid) (hg : g.Legal) (N : Finset g.Y) (Y : N)
    (k : Fin (g.width Y.val.1.val) × Fin (g.width Y.val.2.val)) :
    (blockEquiv g hg N ⟨Y, k⟩).val = Pred.Poincare.torusPoint g Y.val k.1.val k.2.val := by
  rfl

private theorem blockEquiv_index (g : Grid) (hg : g.Legal) (N : Finset g.Y) (Y : N)
    (k : Fin (g.width Y.val.1.val) × Fin (g.width Y.val.2.val)) :
    g.index (blockEquiv g hg N ⟨Y, k⟩).val = Y.val := by
  rw [blockEquiv_val]
  exact Pred.Poincare.torusPoint_index g hg Y.val k.1.isLt k.2.isLt

/-- Keep an offset when `s = 1`, and reverse it in the interval otherwise. -/
private def offsetEquiv (s : ℤ) {w w' : ℕ} (h : w = w') : Fin w ≃ Fin w' :=
  if s = 1 then finCongr h else Fin.revPerm.trans (finCongr h)

private theorem offsetEquiv_spec (s : ℤ) {w w' : ℕ} (h : w = w') (k : Fin w) :
    if s = 1 then k.val = (offsetEquiv s h k).val
    else k.val + (offsetEquiv s h k).val + 1 = w := by
  unfold offsetEquiv
  split_ifs
  · rfl
  · simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
    omega

/-- The first coordinate of a block point, measured from the start of its interval. -/
private theorem torusPoint_offset₀ (g : Grid) (hg : g.Legal) (Y : g.Y) {i : ℕ}
    (hi : i < g.width Y.1.val) (j : ℕ) :
    (Pred.Poincare.torusPoint g Y i j).1.val - axisStart g.L g.remainder Y.1.val = i := by
  have h : (Pred.Poincare.torusPoint g Y i j).1.val = Pred.Poincare.axisPoint g Y.1 i :=
    ZMod.val_natCast_of_lt (Pred.Poincare.axisPoint_lt g hg Y.1 hi)
  rw [h, Pred.Poincare.axisPoint, Nat.add_sub_cancel_left]

/-- The second coordinate of a block point, measured from the start of its interval. -/
private theorem torusPoint_offset₁ (g : Grid) (hg : g.Legal) (Y : g.Y) (i : ℕ) {j : ℕ}
    (hj : j < g.width Y.2.val) :
    (Pred.Poincare.torusPoint g Y i j).2.val - axisStart g.L g.remainder Y.2.val = j := by
  have h : (Pred.Poincare.torusPoint g Y i j).2.val = Pred.Poincare.axisPoint g Y.2 j :=
    ZMod.val_natCast_of_lt (Pred.Poincare.axisPoint_lt g hg Y.2 hj)
  rw [h, Pred.Poincare.axisPoint, Nat.add_sub_cancel_left]

end CompactMovePatchLift

open CompactMovePatchLift in
theorem CompactMovePatchLift.proof : CompactMovePatchLift.Stmt := by
  intro g g' hg hg' _ A A' s m _ hcells
  have h₀ : ∀ Y : neighbourhood A s,
      g.width Y.val.1.val = g'.width (m.equiv Y).val.1.val :=
    fun Y => (hcells Y 0).1
  have h₁ : ∀ Y : neighbourhood A s,
      g.width Y.val.2.val = g'.width (m.equiv Y).val.2.val :=
    fun Y => (hcells Y 1).1
  let E := blockEquiv g hg (neighbourhood A s)
  let E' := blockEquiv g' hg' (neighbourhood A' s)
  let F := Equiv.sigmaCongr
    (β₁ := fun Y : neighbourhood A s => Fin (g.width Y.val.1.val) × Fin (g.width Y.val.2.val))
    (β₂ := fun Y : neighbourhood A' s => Fin (g'.width Y.val.1.val) × Fin (g'.width Y.val.2.val))
    m.equiv fun Y => (offsetEquiv (m.sign 0) (h₀ Y)).prodCongr (offsetEquiv (m.sign 1) (h₁ Y))
  let fine := E.symm.trans (F.trans E')
  have hfine : ∀ p, fine (E p) = E' (F p) := fun p => by
    simp only [fine, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hblock : ∀ x, g'.index (fine x).val =
      (m.equiv ⟨g.index x.val, x.property⟩).val := by
    intro x
    obtain ⟨⟨Y, k⟩, rfl⟩ := E.surjective x
    have hY : (⟨g.index (E ⟨Y, k⟩).val, (E ⟨Y, k⟩).property⟩ : neighbourhood A s) = Y :=
      Subtype.ext (blockEquiv_index g hg _ Y k)
    rw [hY, hfine]
    exact blockEquiv_index g' hg' _ _ _
  refine ⟨{ fine := fine, observation := m.equiv, fine_block := hblock,
            obs_block := fun _ => rfl }, ?_⟩
  intro x j
  change let y := if j = 0 then (g.index x.val).1.val else (g.index x.val).2.val
    let z := if j = 0 then x.val.1.val else x.val.2.val
    let y' := if j = 0 then (g'.index (fine x).val).1.val else (g'.index (fine x).val).2.val
    let z' := if j = 0 then (fine x).val.1.val else (fine x).val.2.val
    g.width y = g'.width y' ∧
      if m.sign j = 1 then
        z - axisStart g.L g.remainder y = z' - axisStart g'.L g'.remainder y'
      else
        (z - axisStart g.L g.remainder y) +
          (z' - axisStart g'.L g'.remainder y') + 1 = g.width y
  obtain ⟨⟨Y, k⟩, rfl⟩ := E.surjective x
  have hi : g.index (E ⟨Y, k⟩).val = Y.val := blockEquiv_index g hg _ Y k
  have hi' : g'.index (E' (F ⟨Y, k⟩)).val = (m.equiv Y).val :=
    blockEquiv_index g' hg' _ _ _
  have hx : (E ⟨Y, k⟩).val = Pred.Poincare.torusPoint g Y.val k.1.val k.2.val :=
    blockEquiv_val g hg _ Y k
  have hx' : (E' (F ⟨Y, k⟩)).val = Pred.Poincare.torusPoint g' (m.equiv Y).val
      (offsetEquiv (m.sign 0) (h₀ Y) k.1).val (offsetEquiv (m.sign 1) (h₁ Y) k.2).val :=
    blockEquiv_val g' hg' _ _ _
  rw [hfine]
  simp only [hi, hi']
  rw [hx, hx']
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ite_true]
    refine ⟨h₀ Y, ?_⟩
    rw [torusPoint_offset₀ g hg Y.val k.1.isLt,
      torusPoint_offset₀ g' hg' (m.equiv Y).val (offsetEquiv (m.sign 0) (h₀ Y) k.1).isLt]
    exact offsetEquiv_spec _ _ _
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    refine ⟨h₁ Y, ?_⟩
    rw [torusPoint_offset₁ g hg Y.val _ k.2.isLt,
      torusPoint_offset₁ g' hg' (m.equiv Y).val _ (offsetEquiv (m.sign 1) (h₁ Y) k.2).isLt]
    exact offsetEquiv_spec _ _ _

end SigmaModel
