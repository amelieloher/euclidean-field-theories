module

public import Phi44.Proofs.Foundations.GPPS.Limit.PortShift
public import Phi44.Proofs.Foundations.GPPS.Limit.BlockRelabel
import Mathlib.Data.List.NodupEquivFin

/-! # Local block observations are preserved by translating their labels -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

private noncomputable def portRelabel (a : Site) (L L' : List (Port Site))
    (hL : L.Nodup) (hL' : L'.Nodup) (he : ∀ p, p ∈ L ↔ translatePort a p ∈ L') :
    Fin L.length ≃ Fin L'.length := by
  letI : DecidableEq Site := Classical.decEq Site
  exact (List.Nodup.getEquiv L hL).trans
    (((translatePort a).subtypeEquiv he).trans (List.Nodup.getEquiv L' hL').symm)

private noncomputable def portIndex (L : List (Port Site)) (p : Port Site) : Option (Fin L.length) := by
  classical
  letI : DecidableEq Site := Classical.decEq Site
  exact if h : L.idxOf p < L.length then some ⟨L.idxOf p, h⟩ else none

private theorem portRelabel_index (a : Site) (L L' : List (Port Site))
    (hL : L.Nodup) (hL' : L'.Nodup) (he : ∀ p, p ∈ L ↔ translatePort a p ∈ L') (p : Port Site) :
    portIndex L' (translatePort a p) =
      (portIndex L p).map (portRelabel a L L' hL hL' he) := by
  classical
  let _ : DecidableEq Site := Classical.decEq Site
  by_cases hp : p ∈ L
  · have hp' := (he p).mp hp
    simp only [portIndex, dite_eq_left (List.idxOf_lt_length_iff.mpr hp),
      dite_eq_left (List.idxOf_lt_length_iff.mpr hp'), Option.map_some, Option.some.injEq]
    apply (List.Nodup.getEquiv L' hL').injective
    simp only [portRelabel, Equiv.trans_apply, Equiv.apply_symm_apply]
    apply Subtype.ext
    have H (l : List (Port Site)) (h : l.Nodup) (p : Port Site) (hp : p ∈ l) :
        (List.Nodup.getEquiv l h ⟨l.idxOf p, List.idxOf_lt_length_iff.mpr hp⟩).val = p :=
      by simp [List.Nodup.getEquiv]
    simp only [Equiv.subtypeEquiv, Equiv.coe_fn_mk]
    rw [H L' hL' _ hp', H L hL _ hp]
  · have hp' := mt (he p).mpr hp
    simp only [portIndex, dite_eq_right (mt List.idxOf_lt_length_iff.mp hp),
      dite_eq_right (mt List.idxOf_lt_length_iff.mp hp'), Option.map_none]

private noncomputable def colouredIndex (L R : List (Port Site)) (p : ColouredPort Site) :
    Option (Fin L.length ⊕ Fin R.length) :=
  if p.1 then (portIndex R p.2).map Sum.inr else (portIndex L p.2).map Sum.inl

private theorem blockMatrix_viaIndex (L R : List (Port Site))
    (t : LocalTangling L.length R.length) (p q : ColouredPort Site) :
    blockMatrix L R t p q = match colouredIndex L R p, colouredIndex L R q with
      | some i, some j => t i j
      | _, _ => false := by
  dsimp only [blockMatrix, colouredIndex, portIndex]
  split_ifs <;> first | contradiction | simp only [Option.map_some, Option.map_none]

private theorem colouredIndex_relabel (a : Site) (L L' R R' : List (Port Site))
    (hL : L.Nodup) (hL' : L'.Nodup) (hR : R.Nodup) (hR' : R'.Nodup)
    (hl : ∀ p, p ∈ L ↔ translatePort a p ∈ L') (hr : ∀ p, p ∈ R ↔ translatePort a p ∈ R')
    (p : ColouredPort Site) :
    colouredIndex L' R' (shiftPort a p) = (colouredIndex L R p).map
      (Equiv.sumCongr (portRelabel a L L' hL hL' hl) (portRelabel a R R' hR hR' hr)) := by
  rw [translatePort_coloured]
  rcases p with ⟨c, p⟩
  cases c
  · simp only [colouredIndex, Bool.false_eq_true, ite_false]
    rw [portRelabel_index a L L' hL hL' hl p, Option.map_map, Option.map_map]
    rfl
  · simp only [colouredIndex, ite_true]
    rw [portRelabel_index a R R' hR hR' hr p, Option.map_map, Option.map_map]
    rfl

@[expose] public def pullBlock (a : Site) (M : BlockMatrix) : BlockMatrix :=
  fun p q => M (shiftPort a p) (shiftPort a q)

private theorem blockMatrix_relabel (a : Site) (L L' R R' : List (Port Site))
    (hL : L.Nodup) (hL' : L'.Nodup) (hR : R.Nodup) (hR' : R'.Nodup)
    (hl : ∀ p, p ∈ L ↔ translatePort a p ∈ L') (hr : ∀ p, p ∈ R ↔ translatePort a p ∈ R')
    (t : LocalTangling L'.length R'.length) :
    let e := Equiv.sumCongr (portRelabel a L L' hL hL' hl) (portRelabel a R R' hR hR' hr)
    pullBlock a (blockMatrix L' R' t) = blockMatrix L R (fun i j => t (e i) (e j)) := by
  intro e
  funext p q
  unfold pullBlock
  rw [blockMatrix_viaIndex, blockMatrix_viaIndex,
    colouredIndex_relabel a L L' R R' hL hL' hR hR' hl hr p,
    colouredIndex_relabel a L L' R R' hL hL' hR hR' hl hr q]
  cases colouredIndex L R p <;> cases colouredIndex L R q <;> rfl

private theorem tangling_weight_relabel {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) {s s' t t' : ℕ} (hs : Even s) (ht : Even t)
    (e : Fin s ≃ Fin s') (f : Fin t ≃ Fin t') (p : LocalTangling s' t') :
    ρ s t (fun i j => p (Equiv.sumCongr e f i) (Equiv.sumCongr e f j)) = ρ s' t' p := by
  have he : s = s' := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hf : t = t' := by simpa only [Fintype.card_fin] using Fintype.card_congr f
  subst s'
  subst t'
  exact tangling_family_colour_permutation hρ hs ht e f p

private noncomputable def tanglingRelabel {s s' t t' : ℕ} (e : Fin s ≃ Fin s') (f : Fin t ≃ Fin t') :
    LocalTangling s' t' ≃ LocalTangling s t :=
  let g := Equiv.sumCongr e f
  { toFun := fun p i j => p (g i) (g j)
    invFun := fun p i j => p (g.symm i) (g.symm j)
    left_inv := fun p => funext fun i => funext fun j => by simp
    right_inv := fun p => funext fun i => funext fun j => by simp }

private theorem blockObservationMass_relabel {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) (a : Site) (L L' R R' : List (Port Site))
    (hL : L.Nodup) (hL' : L'.Nodup) (hR : R.Nodup) (hR' : R'.Nodup)
    (hl : ∀ p, p ∈ L ↔ translatePort a p ∈ L') (hr : ∀ p, p ∈ R ↔ translatePort a p ∈ R')
    (hLe : Even L.length) (hRe : Even R.length) (T : Set BlockMatrix) :
    blockObservationMass ρ L' R' (pullBlock a ⁻¹' T) = blockObservationMass ρ L R T := by
  classical
  let e := portRelabel a L L' hL hL' hl
  let f := portRelabel a R R' hR hR' hr
  let E := tanglingRelabel e f
  unfold blockObservationMass
  refine (Finset.sum_congr rfl fun p _ => ?_).trans (E.sum_comp _)
  have heq : pullBlock a (blockMatrix L' R' p) = blockMatrix L R (E p) :=
    blockMatrix_relabel a L L' R R' hL hL' hR hR' hl hr p
  rw [Set.mem_preimage, heq]
  by_cases hp : blockMatrix L R (E p) ∈ T
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact (tangling_weight_relabel hρ hLe hRe e f p).symm
  · rw [ite_eq_right hp, ite_eq_right hp]

public theorem assignedBlockMass_shift {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) (a x : Site) (n m : Current (Option Site)) (T : Set BlockMatrix) :
    assignedBlockMass ρ (x + a) (translatedAssignment a n) (translatedAssignment a m)
      (pullBlock a ⁻¹' T) = assignedBlockMass ρ x n m T := by
  classical
  let L := assignedPorts x n
  let L' := assignedPorts (x + a) (translatedAssignment a n)
  let R := assignedPorts x m
  let R' := assignedPorts (x + a) (translatedAssignment a m)
  have hL : L.Nodup := sourceless_portList_nodup _ _ _
  have hL' : L'.Nodup := sourceless_portList_nodup _ _ _
  have hR : R.Nodup := sourceless_portList_nodup _ _ _
  have hR' : R'.Nodup := sourceless_portList_nodup _ _ _
  have hl := assignedPorts_shift a x n
  have hr := assignedPorts_shift a x m
  have hs : L.length = L'.length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (portRelabel a L L' hL hL' hl)
  have ht : R.length = R'.length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (portRelabel a R R' hR hR' hr)
  change (if Even L'.length ∧ Even R'.length then _ else 0) =
    (if Even L.length ∧ Even R.length then _ else 0)
  rw [← hs, ← ht]
  split_ifs with h
  · exact blockObservationMass_relabel hρ a L L' R R' hL hL' hR hR' hl hr h.1 h.2 T
  · rfl

end Phi44.Proofs.GPPSLimit
