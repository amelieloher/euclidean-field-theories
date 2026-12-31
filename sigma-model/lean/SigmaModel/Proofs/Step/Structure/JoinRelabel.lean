module

public import SigmaModel.Proofs.Step.Structure.JoinGeometry

/-! Reindexing the joined-cover sum on its nonzero terms (L2108–L2114, L2137). -/

public section

namespace SigmaModel.StepRestoration

noncomputable section

local instance (priority := 10000) (α : Type) : DecidableEq α := Classical.decEq α

open Classical Bg.Polymer

/-- Relabel a family of finite sets with locally injective maps on its possible labels. -/
theorem tsum_finset_image {A B 𝕜 : Type} [RCLike 𝕜]
    {f : Finset A → 𝕜} {g : Finset B → 𝕜} {m : A → B}
    {S : Set A} {T : Set B} (hm : Set.InjOn m S)
    (hl : ∀ y ∈ T, ∃ x ∈ S, m x = y)
    (hf : ∀ E, f E ≠ 0 → ↑E ⊆ S) (hg : ∀ E, g E ≠ 0 → ↑E ⊆ T)
    (he : ∀ E : Finset A, ↑E ⊆ S → g (E.image m) = f E) :
    (∑' E, g E) = ∑' E, f E := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun E : Function.support f => E.val.image m) ?_ ?_ ?_
  · intro E F h
    change E.val.image m = F.val.image m at h
    apply Subtype.ext
    apply Finset.Subset.antisymm
    · intro x hx
      have hp : m x ∈ F.val.image m := by rw [← h]; exact Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hp
      exact (hm (hf F.val F.property hy) (hf E.val E.property hx) hxy) ▸ hy
    · intro y hy
      have hp : m y ∈ E.val.image m := by rw [h]; exact Finset.mem_image_of_mem _ hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hp
      exact (hm (hf E.val E.property hx) (hf F.val F.property hy) hxy) ▸ hx
  · intro E hE
    let lift (x : E) := Classical.choose (hl x.val (hg E hE x.property))
    have hLift (x : E) := Classical.choose_spec (hl x.val (hg E hE x.property))
    let A := E.attach.image lift
    have hA : ↑A ⊆ S := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hLift y).1
    have hi : A.image m = E := by
      ext y
      simp only [A, Finset.image_image, Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨z, _, rfl⟩
        rw [(hLift z).2]
        exact z.property
      · intro hy
        exact ⟨⟨y, hy⟩, Finset.mem_attach _ _, (hLift ⟨y, hy⟩).2⟩
    have hn : f A ≠ 0 := by rw [← he A hA, hi]; exact hE
    exact ⟨⟨A, hn⟩, hi⟩
  · intro E
    exact he E.val (hf E.val E.property)

theorem toLeft_image {A B A' B' : Type} (f : A → A') (g : B → B')
    (E : Finset (A ⊕ B)) :
    (E.image (Sum.map f g)).toLeft = E.toLeft.image f := by
  ext x
  simp only [Finset.mem_toLeft, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, h⟩
    cases y with
    | inl y => exact ⟨y, hy, Sum.inl.inj h⟩
    | inr y => cases h
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Sum.inl y, hy, rfl⟩

theorem toRight_image {A B A' B' : Type} (f : A → A') (g : B → B')
    (E : Finset (A ⊕ B)) :
    (E.image (Sum.map f g)).toRight = E.toRight.image g := by
  ext x
  simp only [Finset.mem_toRight, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, h⟩
    cases y with
    | inl y => cases h
    | inr y => exact ⟨y, hy, Sum.inr.inj h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Sum.inr y, hy, rfl⟩

end

end SigmaModel.StepRestoration
