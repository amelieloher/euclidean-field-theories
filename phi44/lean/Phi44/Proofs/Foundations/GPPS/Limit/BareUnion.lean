module

public import Phi44.Proofs.Foundations.GPPS.Limit.BondShift

/-! # Joining exact assignments on disjoint bond sets -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

public theorem oriented_support_add {E F : Finset (Site × Fin 4)} {n m : Current (Option Site)}
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond) (hm : ∀ e, m e ≠ 0 → e ∈ F.image positiveBond) :
    ∀ e, (n + m) e ≠ 0 → e ∈ (E ∪ F).image positiveBond := by
  classical
  intro e he
  rw [Finset.image_union, Finset.mem_union]
  by_contra! h
  exact he (by simp only [Finsupp.add_apply, not_not.mp (mt (hn e) h.1),
    not_not.mp (mt (hm e) h.2), add_zero])

private theorem oriented_add_left {E F : Finset (Site × Fin 4)} (hd : Disjoint E F)
    {n m : Current (Option Site)} (hm : ∀ e, m e ≠ 0 → e ∈ F.image positiveBond)
    {e : Site × Fin 4} (he : e ∈ E) : (n + m) (positiveBond e) = n (positiveBond e) := by
  have H : m (positiveBond e) = 0 := by
    by_contra h
    obtain ⟨f, hf, he'⟩ := Finset.mem_image.mp (hm _ h)
    exact Finset.disjoint_left.mp hd he (positiveBond_injective he' ▸ hf)
  exact (Finsupp.add_apply _ _ _).trans (by rw [H, add_zero])

private theorem oriented_add_right {E F : Finset (Site × Fin 4)} (hd : Disjoint E F)
    {n m : Current (Option Site)} (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond)
    {e : Site × Fin 4} (he : e ∈ F) : (n + m) (positiveBond e) = m (positiveBond e) := by
  rw [add_comm]
  exact oriented_add_left hd.symm hn he

public theorem oriented_weight_union {E F : Finset (Site × Fin 4)} (hd : Disjoint E F)
    {n m : Current (Option Site)}
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond) (hm : ∀ e, m e ≠ 0 → e ∈ F.image positiveBond) :
    orientedWeight (E ∪ F) (n + m) = orientedWeight E n * orientedWeight F m := by
  classical
  unfold orientedWeight
  rw [Finset.prod_union hd]
  congr 1
  · exact Finset.prod_congr rfl fun e he => by rw [oriented_add_left hd hm he]
  · exact Finset.prod_congr rfl fun e he => by rw [oriented_add_right hd hn he]

public theorem oriented_test_union {E F : Finset (Site × Fin 4)} (hd : Disjoint E F)
    {n m : Current (Option Site)}
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond) (hm : ∀ e, m e ≠ 0 → e ∈ F.image positiveBond)
    (φ : Field) : orientedTest (E ∪ F) (n + m) φ = orientedTest E n φ * orientedTest F m φ := by
  classical
  unfold orientedTest weakeningLog
  rw [Finset.prod_union hd, Finset.sum_union hd, neg_add, Real.exp_add, mul_mul_mul_comm]
  congr 2
  · exact Finset.prod_congr rfl fun e he => by rw [oriented_add_left hd hm he]
  · exact Finset.prod_congr rfl fun e he => by rw [oriented_add_right hd hn he]

@[expose] public def orientedAtom (E : Finset (Site × Fin 4))
    (n m : Current (Option Site)) : Set (TangledPair Site) :=
  {q | q.1 ∈ bareAtom (E.image positiveBond) n m}

public theorem oriented_atom_union {E F : Finset (Site × Fin 4)} (hd : Disjoint E F)
    {n₁ n₂ m₁ m₂ : Current (Option Site)}
    (hn₁ : ∀ e, n₁ e ≠ 0 → e ∈ E.image positiveBond)
    (hn₂ : ∀ e, n₂ e ≠ 0 → e ∈ F.image positiveBond)
    (hm₁ : ∀ e, m₁ e ≠ 0 → e ∈ E.image positiveBond)
    (hm₂ : ∀ e, m₂ e ≠ 0 → e ∈ F.image positiveBond) :
    orientedAtom E n₁ m₁ ∩ orientedAtom F n₂ m₂ =
      orientedAtom (E ∪ F) (n₁ + n₂) (m₁ + m₂) := by
  classical
  ext q
  have H (k l : Current (Option Site)) (r : Edge (Option Site) → ℕ)
      (hk : ∀ e, k e ≠ 0 → e ∈ E.image positiveBond)
      (hl : ∀ e, l e ≠ 0 → e ∈ F.image positiveBond) :
      ((∀ e ∈ E.image positiveBond, r e = k e) ∧ (∀ e ∈ F.image positiveBond, r e = l e)) ↔
        ∀ e ∈ (E ∪ F).image positiveBond, r e = (k + l) e := by
    have H₁ (e : Site × Fin 4) (he : e ∈ E) := oriented_add_left (n := k) hd hl he
    have H₂ (e : Site × Fin 4) (he : e ∈ F) := oriented_add_right (m := l) hd hk he
    simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨h₁, h₂⟩ _ ⟨e, he | he, rfl⟩
      · rw [H₁ e he]
        exact h₁ _ ⟨e, he, rfl⟩
      · rw [H₂ e he]
        exact h₂ _ ⟨e, he, rfl⟩
    · intro h
      constructor
      · rintro _ ⟨e, he, rfl⟩
        rw [← H₁ e he]
        exact h _ ⟨e, Or.inl he, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        rw [← H₂ e he]
        exact h _ ⟨e, Or.inr he, rfl⟩
  change ((_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ _)
  rw [and_and_and_comm]
  exact and_congr (H n₁ n₂ q.1.1 hn₁ hn₂) (H m₁ m₂ q.1.2 hm₁ hm₂)

end Phi44.Proofs.GPPSLimit
