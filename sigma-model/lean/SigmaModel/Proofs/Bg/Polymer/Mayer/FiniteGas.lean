module

public import SigmaModel.Proofs.Bg.Polymer.Mayer.Relabel
public import Mathlib.Data.Fintype.Perm

/-!
# Ordered gas coefficients for MayerUrsell

At L1712, hard-core factors in the ordered sum exclude repeats and conflicting selections.
-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg.Mayer

open Polymer Finset

variable {P B V : Type*} (supp : P → Finset B) (z : P → ℂ)

/-- Incompatibility between positions in a labeling of a finite vertex type. -/
@[expose] noncomputable def labeledGraph (x : V → P) : SimpleGraph V :=
  overlapGraph (supp ∘ x)

theorem labeledGraph_adj (x : V → P) (i j : V) :
    (labeledGraph supp x).Adj i j ↔ i ≠ j ∧ ¬ Disjoint (supp (x i)) (supp (x j)) := by
  rw [labeledGraph, overlapGraph, SimpleGraph.fromRel_adj]
  simp only [Function.comp_apply, disjoint_comm (a := supp (x j)) (b := supp (x i)), or_self]

/-- Pulling labels back along a bijection relabels the incompatibility graph. -/
noncomputable def labeledGraphIso {W : Type*} (e : V ≃ W) (x : W → P) :
    labeledGraph supp (x ∘ e) ≃g labeledGraph supp x where
  toEquiv := e
  map_rel_iff' := by
    intro i j
    simp only [labeledGraph_adj, Function.comp_apply, e.injective.ne_iff]

variable [Fintype V]

private noncomputable def labelImage (x : V → P) : Finset P := univ.image x

private theorem hardCore_eq_ite (hne : ∀ p, (supp p).Nonempty) (x : V → P) :
    hardCore (labeledGraph supp x) =
      if Function.Injective x ∧ pairwiseDisjoint supp (labelImage x) then 1 else 0 := by
  classical
  have h : ¬ (labeledGraph supp x).edgeFinset.Nonempty ↔
      Function.Injective x ∧ pairwiseDisjoint supp (labelImage x) := by
    rw [not_nonempty_iff_eq_empty, SimpleGraph.edgeFinset_eq_empty,
      SimpleGraph.eq_bot_iff_forall_not_adj]
    simp only [labeledGraph_adj]
    constructor
    · intro h
      have hd := fun i j hij => not_not.mp (fun hn => h i j ⟨hij, hn⟩)
      refine ⟨fun i j he => ?_, ?_⟩
      · by_contra hij
        obtain ⟨b, hb⟩ := hne (x i)
        exact Finset.disjoint_left.mp (hd i j hij) hb (he ▸ hb)
      · intro p hp q hq hpq
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        obtain ⟨j, _, rfl⟩ := mem_image.mp hq
        exact hd i j (ne_of_apply_ne x hpq)
    · intro ⟨hi, hd⟩ i j ⟨hne, hn⟩
      exact hn (hd _ (mem_image_of_mem x (mem_univ i)) _
        (mem_image_of_mem x (mem_univ j)) (hi.ne hne))
  unfold hardCore
  by_cases he : (labeledGraph supp x).edgeFinset.Nonempty
  · rw [ite_eq_left he, ite_eq_right (fun hh => (h.mpr hh) he)]
  · rw [ite_eq_right he, ite_eq_left (h.mp he)]

variable [Fintype P]

/-- The unnormalized gas coefficient over a finite set of positions. -/
@[expose] noncomputable def gasRaw : ℂ :=
  ∑ x : V → P, hardCore (labeledGraph supp x) * ∏ i, z (x i)

/-- The unnormalized connected coefficient over a finite set of positions. -/
@[expose] noncomputable def connectedRaw : ℂ :=
  ∑ x : V → P, (ursell (labeledGraph supp x) : ℂ) * ∏ i, z (x i)

private theorem sum_labelImage_fiber {n : ℕ} (D : Finset P) (hD : D.card = n) :
    ∑ x ∈ (univ : Finset (Fin n → P)).filter
      (fun x => labelImage x = D ∧ Function.Injective x), (∏ i, z (x i)) =
        (n.factorial : ℂ) * ∏ p ∈ D, z p := by
  let const := ∏ p ∈ D, z p
  let eD := D.equivFinOfCardEq hD
  let toLabels : (Fin n ≃ D) → (Fin n → P) := fun e i => e i
  have card_enum : Fintype.card (Fin n ≃ D) = n.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) eD),
      Fintype.card_perm, Fintype.card_fin]
  calc
    _ = ∑ _ : Fin n ≃ D, const := by
      symm
      refine sum_bij (fun e _ => toLabels e) ?_ ?_ ?_ ?_
      · intro e _
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨?_, Subtype.val_injective.comp e.injective⟩
        ext p
        constructor
        · intro hp
          obtain ⟨i, _, rfl⟩ := mem_image.mp hp
          exact (e i).property
        · intro hp
          obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
          exact mem_image.mpr ⟨i, mem_univ i, congrArg Subtype.val hi⟩
      · intro e _ f _ h
        exact Equiv.ext (fun i => Subtype.ext (congrFun h i))
      · intro x hx
        have ⟨himage, hinj⟩ := (mem_filter.mp hx).2
        let g : Fin n → D := fun i =>
          ⟨x i, himage ▸ mem_image_of_mem x (mem_univ i)⟩
        have hsurj : Function.Surjective g := by
          intro p
          have hp : p.val ∈ labelImage x := himage.symm ▸ p.property
          obtain ⟨i, _, hi⟩ := mem_image.mp hp
          exact ⟨i, Subtype.ext hi⟩
        exact ⟨Equiv.ofBijective g ⟨fun i j hij => hinj (congrArg Subtype.val hij), hsurj⟩,
          mem_univ _, rfl⟩
      · intro e _
        exact (prod_subtype D (fun _ => Iff.rfl) z).trans
          (Fintype.prod_equiv e (fun i => z (e i)) (fun p => z p) (fun _ => rfl)).symm
    _ = _ := by simp [card_enum, const, nsmul_eq_mul]

/-- Every disjoint selection in degree n appears in exactly n! orderings. -/
theorem gasRaw_eq_card_sum (hne : ∀ p, (supp p).Nonempty) (n : ℕ) :
    gasRaw (V := Fin n) supp z =
      (n.factorial : ℂ) * ∑ D ∈ (univ : Finset P).powersetCard n, gasWeight supp z D := by
  unfold gasRaw
  rw [← sum_fiberwise_of_maps_to (g := labelImage) (t := (univ : Finset (Finset P)))
    (fun i _ => mem_univ (labelImage i))]
  rw [mul_sum, powersetCard_eq_filter, powerset_univ, sum_filter]
  refine sum_congr rfl (fun D _ => ?_)
  by_cases hd : pairwiseDisjoint supp D
  · by_cases hc : D.card = n
    · rw [ite_eq_left hc]
      simp only [gasWeight, hd, ite_true]
      rw [← sum_labelImage_fiber z D hc]
      simp only [sum_filter]
      refine sum_congr (Finset.ext (fun x => by simp)) (fun x _ => ?_)
      by_cases he : labelImage x = D
      · simp only [he, hd, hardCore_eq_ite supp hne, and_true, true_and]
        split_ifs <;> simp_all
      · simp [he]
    · rw [ite_eq_right hc]
      refine sum_eq_zero (fun x hx => ?_)
      have he := (mem_filter.mp hx).2
      have hn : ¬ Function.Injective x := by
        intro hi
        apply hc
        rw [← he, labelImage, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
      simp [hardCore_eq_ite supp hne, hn]
  · have hz : gasWeight supp z D = 0 := ite_eq_right hd
    simp only [hz, mul_zero, ite_self]
    refine sum_eq_zero (fun x hx => ?_)
    simp [hardCore_eq_ite supp hne, (mem_filter.mp hx).2, hd]

end SigmaModel.Bg.Mayer
