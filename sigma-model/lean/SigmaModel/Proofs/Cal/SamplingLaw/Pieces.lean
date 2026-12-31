module

public import SigmaModel.Statements.Cal.Sampling

/-!
# The bonds of one piece for CalSamplingLaw, P2:L4556–4563

A side piece has its horizontal bonds. A face piece has the bonds which do not lie on its
boundary.
-/

public section

namespace SigmaModel.CalSamplingLaw

open Cal Compact

variable {a b : ℕ} {M : Type*} [CommMonoid M]

private theorem mem_bd (x : Box a b) : x ∈ boundary a b ↔
    x.1.val = 0 ∨ x.1.val = a ∨ (0 < b ∧ (x.2.val = 0 ∨ x.2.val = b)) := by
  simp [boundary]

theorem prod_bonds_side (G : ℕ → ℕ → ℕ → ℕ → M) :
    ∏ e ∈ pieceBonds a 0, G e.1.1.val e.1.2.val e.2.1.val e.2.2.val =
      ∏ i ∈ Finset.range a, G i 0 (i+1) 0 := by
  have mem (e : Box a 0 × Box a 0) (he : e ∈ pieceBonds a 0) :
      e.1.1.val + 1 = e.2.1.val ∧ e.1.2.val = 0 ∧ e.2.2.val = 0 := by
    have h1 := e.1.2.isLt
    have h2 := e.2.2.isLt
    simp only [pieceBonds, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he.1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact ⟨h, by omega, by omega⟩
    · omega
  refine Finset.prod_bij (fun e _ => e.1.1.val) ?_ ?_ ?_ ?_
  · intro e he
    have h := mem e he
    have := e.2.1.isLt
    exact Finset.mem_range.2 (by omega)
  · intro e he e' he' h
    have m := mem e he
    have m' := mem e' he'
    exact Prod.ext (Prod.ext (Fin.ext h) (Fin.ext (by omega)))
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    refine ⟨((⟨i, by omega⟩, 0), (⟨i+1, by omega⟩, 0)), ?_, rfl⟩
    simp [pieceBonds]
  · intro e he
    have h := mem e he
    rw [h.2.1, h.2.2, h.1]

theorem prod_bonds_face (G : ℕ → ℕ → ℕ → ℕ → M) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∏ e ∈ pieceBonds a b, G e.1.1.val e.1.2.val e.2.1.val e.2.2.val =
      (∏ i ∈ Finset.range a, ∏ j ∈ Finset.Ico 1 b, G i j (i+1) j) *
        ∏ i ∈ Finset.Ico 1 a, ∏ j ∈ Finset.range b, G i j i (j+1) := by
  have mem (e : Box a b × Box a b) (he : e ∈ pieceBonds a b) :
      (e.1.1.val + 1 = e.2.1.val ∧ e.1.2.val = e.2.2.val ∧ 0 < e.1.2.val ∧ e.1.2.val < b) ∨
      (e.1.1.val = e.2.1.val ∧ e.1.2.val + 1 = e.2.2.val ∧ 0 < e.1.1.val ∧ e.1.1.val < a) := by
    have h1 := e.1.1.isLt
    have h2 := e.1.2.isLt
    have h3 := e.2.1.isLt
    have h4 := e.2.2.isLt
    simp only [pieceBonds, Finset.mem_filter, Finset.mem_univ, true_and, mem_bd] at he
    obtain ⟨h | h, hn⟩ := he
    · have h' := congrArg Fin.val h.2
      exact Or.inl ⟨h.1, h', by omega, by omega⟩
    · have h' := congrArg Fin.val h.1
      exact Or.inr ⟨h', h.2, by omega, by omega⟩
  rw [← Finset.prod_filter_mul_prod_filter_not (pieceBonds a b) (fun e => e.1.2.val = e.2.2.val),
    ← Finset.prod_product', ← Finset.prod_product']
  congr 1
  · refine Finset.prod_bij (fun e _ => (e.1.1.val, e.1.2.val)) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      have := e.2.1.isLt
      have m := mem e he.1
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      omega
    · intro e he e' he' h
      rw [Finset.mem_filter] at he he'
      have m := mem e he.1
      have m' := mem e' he'.1
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
        (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp
      refine ⟨((⟨p.1, by omega⟩, ⟨p.2, by omega⟩), (⟨p.1+1, by omega⟩, ⟨p.2, by omega⟩)),
        ?_, rfl⟩
      simp only [pieceBonds, Finset.mem_filter, Finset.mem_univ, true_and, mem_bd, and_true]
      exact ⟨Or.inl trivial, Or.inr (by omega)⟩
    · intro e he
      rw [Finset.mem_filter] at he
      have m := mem e he.1
      have e1 : e.2.1.val = e.1.1.val + 1 := by omega
      rw [e1, ← he.2]
  · refine Finset.prod_bij (fun e _ => (e.1.1.val, e.1.2.val)) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      have := e.2.2.isLt
      have m := mem e he.1
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      omega
    · intro e he e' he' h
      rw [Finset.mem_filter] at he he'
      have m := mem e he.1
      have m' := mem e' he'.1
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
        (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp
      refine ⟨((⟨p.1, by omega⟩, ⟨p.2, by omega⟩), (⟨p.1, by omega⟩, ⟨p.2+1, by omega⟩)),
        ?_, rfl⟩
      simp only [pieceBonds, Finset.mem_filter, Finset.mem_univ, true_and, mem_bd]
      exact ⟨⟨Or.inr trivial, Or.inr (by omega)⟩, by omega⟩
    · intro e he
      rw [Finset.mem_filter] at he
      have m := mem e he.1
      have e1 : e.2.1.val = e.1.1.val := by omega
      have e2 : e.2.2.val = e.1.2.val + 1 := by omega
      rw [e1, e2]

end SigmaModel.CalSamplingLaw
