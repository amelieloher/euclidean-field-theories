module

public import SigmaModel.Proofs.Bg.Polymer.Gas.ConnectedSelections
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Gas resummation

Proves `GasResummation.Stmt`, the finite activation and joining identity in
L1714–1719, L1743–1748, and L7028. The powerset expansion is adapted from
balaban-lean, `Balaban/Polymer/Gas.lean` (Apache-2.0, repository file LICENSE).
-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg.Polymer.Gas

variable {L H B R : Type*} {cs : L → Finset B} {hs : H → Finset B}
  {link : L → H → Prop}

private def validSelection (hs : H → Finset B) (link : L → H → Prop)
    (D : Finset (L ⊕ H)) : Prop :=
  pairwiseDisjoint hs D.toRight ∧ ∀ l ∈ D.toLeft, ∃ h ∈ D.toRight, link l h

private theorem valid_component (hmeet : ∀ l h, link l h → ¬ Disjoint (cs l) (hs h))
    {D C : Finset (L ⊕ H)} (hD : validSelection hs link D)
    (hC : C ∈ components (Sum.elim cs hs) D) : validSelection hs link C := by
  obtain ⟨x, _, rfl⟩ := mem_components.mp hC
  refine ⟨fun a ha b hb hne => hD.1 a ?_ b ?_ hne, ?_⟩
  · exact Finset.mem_toRight.mpr (component_subset x (Finset.mem_toRight.mp ha))
  · exact Finset.mem_toRight.mpr (component_subset x (Finset.mem_toRight.mp hb))
  · intro l hl
    have hlC := Finset.mem_toLeft.mp hl
    obtain ⟨h, hh, hhlink⟩ := hD.2 l (Finset.mem_toLeft.mpr (component_subset x hlC))
    have hhC := component_closed hlC (Finset.mem_toRight.mp hh) (hmeet l h hhlink)
    exact ⟨h, Finset.mem_toRight.mpr hhC, hhlink⟩

private theorem valid_of_components {D : Finset (L ⊕ H)}
    (hv : ∀ C ∈ components (Sum.elim cs hs) D, validSelection hs link C) :
    validSelection hs link D := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hne
    by_contra hab
    have haD := Finset.mem_toRight.mp ha
    have haC : Sum.inr a ∈ component (Sum.elim cs hs) D (Sum.inr a) :=
      self_mem_component haD
    have hbC := component_closed haC (Finset.mem_toRight.mp hb) hab
    have hvC := hv _ (mem_components.mpr ⟨_, haD, rfl⟩)
    exact hab (hvC.1 a (Finset.mem_toRight.mpr haC) b (Finset.mem_toRight.mpr hbC) hne)
  · intro l hl
    have hlD := Finset.mem_toLeft.mp hl
    have hlC : Sum.inl l ∈ component (Sum.elim cs hs) D (Sum.inl l) := self_mem_component hlD
    have hvC := hv _ (mem_components.mpr ⟨_, hlD, rfl⟩)
    obtain ⟨h, hh, hlink⟩ := hvC.2 l (Finset.mem_toLeft.mpr hlC)
    exact ⟨h, Finset.mem_toRight.mpr (component_subset _ (Finset.mem_toRight.mp hh)), hlink⟩

private theorem toRight_union [DecidableEq (L ⊕ H)] [DecidableEq H]
    (F : Finset (Finset (L ⊕ H))) :
    (F.biUnion id).toRight = F.biUnion Finset.toRight := by
  ext h
  simp only [Finset.mem_toRight, Finset.mem_biUnion, id_eq]

private theorem expand_corrections [Fintype L] [Fintype H] [CommSemiring R]
    (hs : H → Finset B) (link : L → H → Prop) (good : Finset H → Prop)
    (r : L → R) (τ : H → R) :
    (∑ D ∈ (Finset.univ : Finset (Finset H)).filter (fun D =>
        pairwiseDisjoint hs D ∧ good D),
      (∏ h ∈ D, τ h) * ∏ l ∈ Finset.univ.filter (fun l => ∃ h ∈ D, link l h), (1 + r l)) =
      ∑ C ∈ (Finset.univ : Finset (Finset (L ⊕ H))).filter (fun C =>
        validSelection hs link C ∧ good C.toRight), ∏ p ∈ C, Sum.elim r τ p := by
  let marked := (Finset.univ : Finset (Finset H)).filter (fun D =>
    pairwiseDisjoint hs D ∧ good D)
  let active (D : Finset H) := Finset.univ.filter (fun l => ∃ h ∈ D, link l h)
  change (∑ D ∈ marked, (∏ h ∈ D, τ h) * ∏ l ∈ active D, (1 + r l)) = _
  simp_rw [Finset.prod_one_add, Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => x.2.disjSum x.1)
    (fun C => ⟨C.toRight, C.toLeft⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D, E⟩ hx
    simp only [Finset.mem_sigma, marked, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset, active, Finset.subset_iff] at hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [validSelection, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    exact ⟨⟨hx.1.1, fun _ hl => hx.2 hl⟩, hx.1.2⟩
  · intro C hC
    obtain ⟨hv, hg⟩ := (Finset.mem_filter.mp hC).2
    simp only [Finset.mem_sigma, marked, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset, active, Finset.subset_iff]
    exact ⟨⟨hv.1, hg⟩, fun _ hl => hv.2 _ hl⟩
  · rintro ⟨D, E⟩ _
    simp
  · exact fun _ _ => Finset.toLeft_disjSum_toRight
  · rintro ⟨D, E⟩ _
    rw [Finset.prod_disjSum]
    exact mul_comm _ _

end SigmaModel.Bg.Polymer.Gas

namespace SigmaModel

open Bg.Polymer
open Bg.Polymer.Gas

theorem Bg.GasResummation.proof : Bg.GasResummation.Stmt := by
  intro L H B R _ _ _ cs hs link good r τ _ hmeet
  dsimp only
  rw [expand_corrections hs link good r τ]
  refine (sum_by_components (Sum.elim cs hs) (validSelection hs link)
    (fun D => good D.toRight) (fun D => ∏ p ∈ D, Sum.elim r τ p)
    (fun _ => ⟨fun hD _ hC => valid_component hmeet hD hC, valid_of_components⟩)
    (fun _ _ => prod_components _)).trans ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [@Finset.mem_filter, Finset.mem_univ, true_and, @toRight_union, validSelection]

end SigmaModel
