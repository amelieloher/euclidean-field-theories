module

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Attach

/-!
# Permutations of finite enumerations
P2:L2633–2641. The list of incident arguments is invariant up to permutation
under a bijection of its occurrences.
-/

public section

namespace SigmaModel

/-- Enumerating the attached elements of a finset and forgetting the membership
proofs gives a permutation of its ordinary enumeration. -/
theorem finset_attach_toList_perm {α : Type*} (s : Finset α) :
    (s.attach.toList.map Subtype.val).Perm s.toList := by
  classical
  apply (List.perm_ext_iff_of_nodup
    ((Finset.nodup_toList s.attach).map Subtype.val_injective) (Finset.nodup_toList s)).mpr
  intro a
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨b,rfl⟩
    exact b.property
  · intro h
    exact ⟨⟨a,h⟩,rfl⟩

/-- A bijection of two finite occurrence sets preserves the list of mapped
values up to permutation whenever the values agree under the bijection. -/
theorem finset_attach_map_perm {α β R : Type*} {s : Finset α} {t : Finset β}
    (e : s ≃ t) (f : s → R) (g : t → R) (h : ∀ a, f a = g (e a)) :
    (s.attach.toList.map f).Perm (t.attach.toList.map g) := by
  classical
  have hp : (s.attach.toList.map e).Perm t.attach.toList := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList s.attach).map e.injective)
      (Finset.nodup_toList t.attach)).mpr
    intro b
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and, iff_true]
    exact e.surjective b
  have hf : f = g ∘ e := funext h
  rw [hf]
  simpa only [List.map_map] using hp.map g

end SigmaModel
