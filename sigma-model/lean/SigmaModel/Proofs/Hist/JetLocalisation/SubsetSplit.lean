module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset

/-! Splitting the choices of derivatives on the exponent, P2:L2280–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

variable {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {A D : Finset ι}

/-- A choice of labels on a disjoint union is a pair of choices on the two sides. -/
theorem sum_powerset_disjoint (h : Disjoint A D) (F : Finset ι → M) :
    ∑ L ∈ (A ∪ D).powerset, F L =
      ∑ S ∈ A.powerset, ∑ T ∈ D.powerset, F (S ∪ T) := by
  classical
  rw [← Finset.sum_product A.powerset D.powerset
    (fun p : Finset ι × Finset ι => F (p.1 ∪ p.2))]
  refine Finset.sum_bij' (fun L _ => (L ∩ A, L ∩ D)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro L hL
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp h₁) (Finset.mem_powerset.mp h₂))
  · intro L hL
    exact (Finset.inter_union_distrib_left L A D).symm.trans
      (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hL))
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    have hS := Finset.mem_powerset.mp h₁
    have hT := Finset.mem_powerset.mp h₂
    apply Prod.ext
    · change (p.1 ∪ p.2) ∩ A = p.1
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS,
        Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hT), Finset.union_empty]
    · change (p.1 ∪ p.2) ∩ D = p.2
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT,
        Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left hS), Finset.empty_union]
  · intro L hL
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hL)]

theorem union_sdiff_union_of_disjoint (h : Disjoint A D) {S T : Finset ι}
    (hS : S ⊆ A) (hT : T ⊆ D) :
    (A ∪ D) \ (S ∪ T) = (A \ S) ∪ (D \ T) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  have hx : i ∈ A → i ∉ D := fun hi => Finset.disjoint_left.mp h hi
  constructor
  · rintro ⟨h' | h', hs, ht⟩
    · exact Or.inl ⟨h', hs⟩
    · exact Or.inr ⟨h', ht⟩
  · rintro (⟨ha, hns⟩ | ⟨hd, hnt⟩)
    · exact ⟨Or.inl ha, hns, fun ht => hx ha (hT ht)⟩
    · exact ⟨Or.inr hd, fun hs => hx (hS hs) hd, hnt⟩

end SigmaModel.HistoryJetLocalisation




