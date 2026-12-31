module

public import SigmaModel.Defs.Exp.Selections

/-! Finite overlap graphs under locally injective relabeling (L2108–L2114, L2137). -/

public section

namespace SigmaModel.StepRestoration

noncomputable section

local instance (priority := 10000) (α : Type) : DecidableEq α := Classical.decEq α

open Classical Bg.Polymer

/-- Local injectivity suffices to transport an overlap graph. -/
theorem connected_image_iff {A B I J : Type} {f : A → Finset I} {g : B → Finset J}
    {m : A → B} (C : Finset A) (hm : Set.InjOn m (C : Set A))
    (hd : ∀ x ∈ C, ∀ y ∈ C, Disjoint (g (m x)) (g (m y)) ↔ Disjoint (f x) (f y)) :
    connected g (C.image m) ↔ connected f C := by
  let h : ↥(C : Set A) → ↥(C.image m : Set B) :=
    fun x => ⟨m x.val, Finset.mem_image_of_mem _ x.property⟩
  have hb : Function.Bijective h := by
    refine ⟨?_, ?_⟩
    · intro x y he
      exact Subtype.ext (hm x.property y.property (congrArg Subtype.val he))
    · intro y
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let ev := Equiv.ofBijective h hb
  let iso : (overlapGraph f).induce (C : Set A) ≃g
      (overlapGraph g).induce (C.image m : Set B) :=
    { toEquiv := ev
      map_rel_iff' := by
        intro x y
        change (overlapGraph g).Adj (m x.val) (m y.val) ↔
          (overlapGraph f).Adj x.val y.val
        have hne : m x.val ≠ m y.val ↔ x.val ≠ y.val :=
          ⟨fun hh h => hh (congrArg m h), fun hh h => hh (hm x.property y.property h)⟩
        simp only [overlapGraph, SimpleGraph.fromRel_adj, hd x.val x.property y.val y.property,
          hd y.val y.property x.val x.property, hne] }
  exact iso.connected_iff.symm

/-- Disjointness of finite sets is reflected by an injection on a containing set. -/
theorem disjoint_image_iff {A B : Type} {f : A → B} {P Q R : Finset A}
    (hf : Set.InjOn f (P : Set A)) (hQ : Q ⊆ P) (hR : R ⊆ P) :
    Disjoint (Q.image f) (R.image f) ↔ Disjoint Q R := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h x hx hy
    exact h (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
  · intro h x hx hy
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hy
    exact h ha ((hf (hQ ha) (hR hb) (ha'.trans hb'.symm)).symm ▸ hb)

/-- Pairwise disjointness of supports is preserved by local relabeling. -/
theorem pairwiseDisjoint_image_iff {A B I J : Type}
    {f : A → Finset I} {g : B → Finset J} {m : A → B} (C : Finset A)
    (hm : Set.InjOn m (C : Set A))
    (hd : ∀ x ∈ C, ∀ y ∈ C, Disjoint (g (m x)) (g (m y)) ↔ Disjoint (f x) (f y)) :
    pairwiseDisjoint g (C.image m) ↔ pairwiseDisjoint f C := by
  constructor
  · intro h x hx y hy hne
    exact (hd x hx y hy).mp (h (m x) (Finset.mem_image_of_mem _ hx)
      (m y) (Finset.mem_image_of_mem _ hy) (fun he => hne (hm hx hy he)))
  · intro h x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (hd a ha b hb).mpr (h a ha b hb (fun he => hne (congrArg m he)))

end

end SigmaModel.StepRestoration
