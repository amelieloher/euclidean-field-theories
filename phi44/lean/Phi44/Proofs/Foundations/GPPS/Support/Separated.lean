module

public import Phi44.Proofs.Foundations.GPPS.Support.EmbedCurrent
public import Phi44.Proofs.Foundations.GPPS.Support.Cut
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.EquivFin

/-! # Current restrictions to a component and its complement -/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def blockEmbedding {V : Type} (A : Finset V) : Fin A.card ↪ V :=
  A.equivFin.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_range_blockEmbedding {V : Type} (A : Finset V) {x : V} :
    x ∈ Set.range (blockEmbedding A) ↔ x ∈ A := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (A.equivFin.symm i).property
  · intro hx
    use A.equivFin ⟨x, hx⟩
    simp [blockEmbedding]

private theorem cutCurrent_at {V : Type} (A : Finset V) (n : Current V) (b : Edge V) :
    (by classical exact cutCurrent A n b = if ∀ x ∈ b, x ∈ A then n b else 0) := by
  classical
  rw [cutCurrent, Finsupp.filter_apply]

theorem extend_restrict_eq_cut {V W : Type} (A : Finset V) (e : W ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (n : Current V) :
    extendCurrent e (restrictCurrent e n) = cutCurrent A n := by
  classical
  ext b
  rw [extend_restrictCurrent, edge_mem_range_iff, cutCurrent_at]
  simp only [he]

theorem preimage_map_eq_inter {V W : Type} [DecidableEq V] (A S : Finset V)
    (e : W ↪ V) (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) :
    (S.preimage e e.injective.injOn).map e = S ∩ A := by
  ext x
  rw [Finset.mem_inter, ← he]
  simp only [Finset.mem_map, Finset.mem_preimage, Set.mem_range]
  exact ⟨fun ⟨y, hy, heq⟩ => ⟨heq ▸ hy, y, heq⟩, fun ⟨hx, y, heq⟩ => ⟨y, heq ▸ hx, heq⟩⟩

theorem noCross_connected {V : Type} [Fintype V] {A : Finset V} {n : Current V} {x y : V}
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0) (hx : x ∈ A)
    (h : IsingConnected Finset.univ n x y) :
    y ∈ A ∧ IsingConnected Finset.univ (cutCurrent A n) x y := by
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | @tail a b _ hab ih =>
    obtain ⟨ha, hp⟩ := ih
    have hb : b ∈ A := by
      by_contra hb
      exact (Nat.ne_of_gt hab.2.2.2) (hcut a ha b hb)
    have he : cutCurrent A n s(a, b) = n s(a, b) := by
      rw [cutCurrent_at, ite_eq_left]
      exact fun z hz => (Sym2.mem_iff.mp hz).elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    exact ⟨hb, hp.tail ⟨hab.1, hab.2.1, hab.2.2.1, he.symm ▸ hab.2.2.2⟩⟩

theorem cut_connected {V : Type} [Fintype V] (A : Finset V) (n : Current V) {x y : V}
    (h : IsingConnected Finset.univ (cutCurrent A n) x y) :
    IsingConnected Finset.univ n x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    apply ih.tail
    refine ⟨hab.1, hab.2.1, hab.2.2.1, ?_⟩
    have hh := hab.2.2.2
    rw [cutCurrent_at] at hh
    split at hh
    · exact hh
    · exact (Nat.lt_irrefl _ hh).elim

theorem glue_noCross {V W Z : Type} (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A)
    (n : Current W) (m : Current Z) :
    ∀ x ∈ A, ∀ y ∉ A, (extendCurrent e n + extendCurrent f m) s(x, y) = 0 := by
  intro x hx y hy
  rw [Finsupp.add_apply]
  have h₁ : extendCurrent e n s(x, y) = 0 := by
    by_contra h
    exact hy ((he y).mp (extendCurrent_ne_zero_range e n h _ (Sym2.mem_mk_right _ _)))
  have h₂ : extendCurrent f m s(x, y) = 0 := by
    by_contra h
    exact (hf x).mp (extendCurrent_ne_zero_range f m h _ (Sym2.mem_mk_left _ _)) hx
  simp only [h₁, h₂, add_zero]

theorem cut_glue {V W Z : Type} (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A)
    (n : Current W) (m : Current Z) :
    cutCurrent A (extendCurrent e n + extendCurrent f m) = extendCurrent e n := by
  classical
  ext b
  rw [cutCurrent_at]
  by_cases hb : ∀ x ∈ b, x ∈ A
  · rw [ite_eq_left hb, Finsupp.add_apply]
    have hm : extendCurrent f m b = 0 := by
      by_contra hm
      obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective b
      exact (hf x).mp (extendCurrent_ne_zero_range f m hm x (Sym2.mem_mk_left x y))
        (hb x (Sym2.mem_mk_left x y))
    rw [hm, add_zero]
  · rw [ite_eq_right hb]
    by_contra hn
    exact hb fun x hx => (he x).mp (extendCurrent_ne_zero_range e n (Ne.symm hn) x hx)

theorem glue_connected {V W Z : Type} [Fintype V] [Fintype W] (A : Finset V)
    (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A)
    (n : Current W) (m : Current Z) (x y : W) :
    IsingConnected Finset.univ (extendCurrent e n + extendCurrent f m) (e x) (e y) ↔
      IsingConnected Finset.univ n x y := by
  have hh (z : W) : e z ∈ A := (he _).mp ⟨z, rfl⟩
  have hc := cut_glue A e f he hf n m
  rw [← extendCurrent_connected e n]
  exact ⟨fun h => hc ▸ (noCross_connected (glue_noCross A e f he hf n m) (hh x) h).2,
    fun h => cut_connected A _ (hc.symm ▸ h)⟩

end Phi44.Proofs.GPPSSupport
