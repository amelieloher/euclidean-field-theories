module

public import SigmaModel.Statements.Exp.Log
public import SigmaModel.Proofs.Bg.Polymer.Gas.ConnectedSelections

/-!
# ComponentGas (L1483–L1485, L1501–L1505, L1521, L1714)

An output bond and its assigning label belong to the same overlap component.
-/

public section

open Classical

namespace SigmaModel

open Bg.Polymer

private theorem test_components {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type}
    [AddCommGroup G] {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}
    (hS : S.IsLocal T u) (V : Config G n) (D : Finset Λ) :
    S.test T u V D ↔ ∀ C ∈ components S.supp D, S.test T u V C := by
  constructor
  · intro h C hC
    obtain ⟨x, _, rfl⟩ := Gas.mem_components.mp hC
    constructor
    · intro f hf
      obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
      exact h.1 f (Finset.mem_biUnion.mpr ⟨a, Gas.component_subset x ha, hfa⟩)
    · intro f hf hlong
      obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
      have hfD : f ∈ S.graph T D :=
        Finset.mem_biUnion.mpr ⟨a, Gas.component_subset x ha, hfa⟩
      obtain ⟨b, hb, hfb⟩ := Finset.mem_biUnion.mp (h.2 f hfD hlong)
      have base_mem {l : Λ} (hf' : f ∈ T.bondsIn (S.supp l)) : f.1 ∈ S.supp l :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hf').1).1
      have hab : ¬ Disjoint (S.supp a) (S.supp b) :=
        Finset.not_disjoint_iff.mpr ⟨f.1, base_mem hfa, base_mem (hS.outs_sub b hfb)⟩
      exact Finset.mem_biUnion.mpr ⟨b, Gas.component_closed ha hb hab, hfb⟩
  · intro h
    have hD := Gas.component_union (supp := S.supp) (D := D)
    have hcover {a : Λ} (ha : a ∈ D) : ∃ C ∈ components S.supp D, a ∈ C := by
      rw [← hD, Finset.mem_biUnion] at ha
      exact ha
    constructor
    · intro f hf
      obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨C, hC, haC⟩ := hcover ha
      exact (h C hC).1 f (Finset.mem_biUnion.mpr ⟨a, haC, hfa⟩)
    · intro f hf hlong
      obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨C, hC, haC⟩ := hcover ha
      obtain ⟨b, hb, hfb⟩ := Finset.mem_biUnion.mp
        ((h C hC).2 f (Finset.mem_biUnion.mpr ⟨a, haC, hfa⟩) hlong)
      rw [← hD]
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_biUnion.mpr ⟨C, hC, hb⟩, hfb⟩

theorem ComponentGas.proof : ComponentGas.Stmt := by
  intro 𝕜 _ n G Λ _ _ _ S T u hS V
  let valid := fun C => S.valid C ∧ S.test T u V C
  let good := fun C => S.outsOf C = Finset.univ.filter fun f => u < ‖T.diff V f‖
  have hvalid (D : Finset Λ) : valid D ↔ ∀ C ∈ components S.supp D, valid C := by
    change (S.valid D ∧ S.test T u V D) ↔ _
    rw [hS.valid_iff D, test_components hS V D]
    exact ⟨fun h C hC => ⟨h.1 C hC, h.2 C hC⟩,
      fun h => ⟨fun C hC => (h C hC).1, fun C hC => (h C hC).2⟩⟩
  have hsplit := Bg.ConnectedSelections.proof S.supp valid good (fun C => S.weight C V)
    hS.supp_nonempty hvalid (fun D hD => hS.weight_prod V D hD.1 hD.2)
  refine Eq.trans ?_ (hsplit.trans ?_)
  · unfold Selections.gas
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro C _
    by_cases h : S.valid C ∧ S.test T u V C ∧ good C
    · exact (ite_eq_left h).trans (ite_eq_left ⟨⟨h.1, h.2.1⟩, h.2.2⟩).symm
    · exact (ite_eq_right h).trans
        (ite_eq_right fun h' => h ⟨h'.1.1, h'.1.2, h'.2⟩).symm
  · rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Γ _
    have hgood : good (Γ.biUnion id) ↔
        Γ.biUnion S.outsOf = Finset.univ.filter fun f => u < ‖T.diff V f‖ := by
      unfold good
      change (Γ.biUnion id).biUnion S.outs = _ ↔ _
      rw [Finset.biUnion_biUnion]
      rfl
    have hfilter :
        (pairwiseDisjoint (supportUnion S.supp) Γ ∧
          (∀ C ∈ Γ, connected S.supp C ∧ valid C) ∧ good (Γ.biUnion id)) ↔
        (pairwiseDisjoint S.support Γ ∧ (∀ C ∈ Γ, connected S.supp C ∧ S.valid C) ∧
          Γ.biUnion S.outsOf = Finset.univ.filter fun f => u < ‖T.diff V f‖) ∧
        (∀ C ∈ Γ, S.test T u V C) := by
      rw [hgood]
      constructor
      · rintro ⟨hd, hv, hg⟩
        exact ⟨⟨hd, fun C hC => ⟨(hv C hC).1, (hv C hC).2.1⟩, hg⟩,
          fun C hC => (hv C hC).2.2⟩
      · rintro ⟨⟨hd, hv, hg⟩, ht⟩
        exact ⟨hd, fun C hC => ⟨(hv C hC).1, (hv C hC).2, ht C hC⟩, hg⟩
    simp only [Selections.member, Finset.prod_ite_zero]
    by_cases hg : pairwiseDisjoint S.support Γ ∧
        (∀ C ∈ Γ, connected S.supp C ∧ S.valid C) ∧
        Γ.biUnion S.outsOf = Finset.univ.filter fun f => u < ‖T.diff V f‖
    · by_cases ht : ∀ C ∈ Γ, S.test T u V C
      · rw [ite_eq_left (hfilter.mpr ⟨hg, ht⟩), ite_eq_left hg, ite_eq_left ht]
      · rw [ite_eq_right (fun h => ht (hfilter.mp h).2), ite_eq_left hg, ite_eq_right ht]
    · rw [ite_eq_right (fun h => hg (hfilter.mp h).1), ite_eq_right hg]

end SigmaModel


