module

public import SigmaModel.Defs.Exp.Selections
public import SigmaModel.Proofs.Step.InitialHalf.Transport

/-! Reindexing restricted tuples and finite sets in the expansion (L1712–L1719, L1752). -/

@[expose] public section

open scoped Classical

namespace SigmaModel.OutputAgreement

open Bg.Polymer

variable {A B : Type}

noncomputable def tupleMap (f : A → B) (c : Tuple A) : Tuple B :=
  ⟨c.1, fun i => f (c.2 i)⟩

theorem tupleMap_injective {f : A → B} (hf : Function.Injective f) :
    Function.Injective (tupleMap f) := by
  rintro ⟨k, a⟩ ⟨l, b⟩ h
  have hkl := congrArg Sigma.fst h
  change k = l at hkl
  subst l
  congr 1
  funext i
  apply hf
  have h' := Sigma.mk.inj_iff.mp h
  exact congrFun (eq_of_heq h'.2) i

theorem tupleMap_range {p : A → Prop} (c : Tuple A) (hc : ∀ i, p (c.2 i)) :
    c ∈ Set.range (tupleMap (Subtype.val : Subtype p → A)) :=
  ⟨⟨c.1, fun i => ⟨c.2 i, hc i⟩⟩, rfl⟩

/-- An equivalence of the relevant indices reindexes tuple sums, even if infinitely many
indices have zero summands. -/
theorem tsum_tuple_equiv {𝕜 : Type} [RCLike 𝕜] {p : A → Prop} {q : B → Prop}
    (e : Subtype p ≃ Subtype q) (f : Tuple A → 𝕜) (g : Tuple B → 𝕜)
    (hf : ∀ c, f c ≠ 0 → ∀ i, p (c.2 i))
    (hg : ∀ c, g c ≠ 0 → ∀ i, q (c.2 i))
    (he : ∀ c : Tuple (Subtype p),
      f (tupleMap Subtype.val c) = g (tupleMap (Subtype.val ∘ e) c)) :
    ∑' c, f c = ∑' c, g c := by
  rw [← (tupleMap_injective Subtype.val_injective).tsum_eq
    (fun c hc => tupleMap_range c (hf c hc))]
  rw [← (tupleMap_injective Subtype.val_injective).tsum_eq
    (fun c hc => tupleMap_range c (hg c hc))]
  let E : Tuple (Subtype p) ≃ Tuple (Subtype q) :=
    Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => e
  rw [← E.tsum_eq]
  exact tsum_congr he

/-- An equivalence of relevant elements reindexes sums over finite sets. -/
theorem tsum_finset_equiv {𝕜 : Type} [RCLike 𝕜] {p : A → Prop} {q : B → Prop}
    [DecidableEq A] [DecidableEq B] (e : Subtype p ≃ Subtype q)
    (f : Finset A → 𝕜) (g : Finset B → 𝕜)
    (hf : ∀ D, f D ≠ 0 → ∀ x ∈ D, p x)
    (hg : ∀ D, g D ≠ 0 → ∀ x ∈ D, q x)
    (he : ∀ D : Finset (Subtype p),
      f (D.image Subtype.val) = g (D.image (Subtype.val ∘ e))) :
    ∑' D, f D = ∑' D, g D := by
  have hi {Z : Type} [DecidableEq Z] {r : Z → Prop} :
      Function.Injective (fun D : Finset (Subtype r) => D.image Subtype.val) :=
    fun _ _ h => (Finset.image_inj Subtype.val_injective).mp h
  have hr {Z : Type} [DecidableEq Z] {r : Z → Prop} (D : Finset Z) (hD : ∀ x ∈ D, r x) :
      D ∈ Set.range (fun (F : Finset (Subtype r)) => F.image Subtype.val) := by
    refine ⟨D.subtype r, ?_⟩
    ext x
    simp [Finset.mem_image, Finset.mem_subtype]
    exact hD x
  rw [← hi.tsum_eq (fun D hD => hr D (hf D hD))]
  rw [← hi.tsum_eq (fun D hD => hr D (hg D hD))]
  rw [← e.finsetCongr.tsum_eq]
  apply tsum_congr
  intro D
  rw [he D]
  congr 1
  simp [Equiv.finsetCongr, Finset.map_eq_image, Finset.image_image, Function.comp_def]

end SigmaModel.OutputAgreement
