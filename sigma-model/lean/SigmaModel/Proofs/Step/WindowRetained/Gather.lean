module

public import SigmaModel.Proofs.Step.WindowRetained.FiniteLowOrder
public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! Regrouping finite retained contributions, LowWindowRetainedBound, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Finset Classical

section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
  (S : Selections 𝕜 n G Λ) (T : Periods G) (o : G) (V : Config G n)

/-- The single-label contribution with its anchor and base test. -/
@[expose] noncomputable def singleValue (a : Λ) : 𝕜 :=
  if S.IsBase {a} then (S.anchor a o : 𝕜) * S.weight {a} V else 0

/-- The ordered pair in the logarithm, including the product-of-means subtraction. -/
@[expose] noncomputable def pairValue (p : Λ × Λ) : 𝕜 :=
  if S.order p.1 + S.order p.2 < 6 ∧ ¬ Disjoint (S.supp p.1) (S.supp p.2) then
    (((S.anchor p.1 o + S.anchor p.2 o) / 2 : ℝ) : 𝕜) *
      ((if p.1 ≠ p.2 ∧ S.IsBase {p.1, p.2} then S.weight {p.1, p.2} V else 0) -
        if S.IsBase {p.1} ∧ S.IsBase {p.2} then S.weight {p.1} V * S.weight {p.2} V else 0)
  else 0

/-- The pair's support key. -/
@[expose] noncomputable def pairSupport (p : Λ × Λ) : Finset G := S.supp p.1 ∪ S.supp p.2

/-- The pair's graph key. -/
@[expose] noncomputable def pairGraph (p : Λ × Λ) : Finset (EdgeOf G) :=
  T.bondsIn (S.supp p.1) ∪ T.bondsIn (S.supp p.2)

private theorem key_lowOrder (u : ℝ) (P Q : Finset G) (H : Finset (EdgeOf G))
    (L : Finset Λ) (hL : ∀ a, a ∈ L ↔ S.order a < 6 ∧ S.supp a ⊆ P)
    (ho : ∀ a, 2 ≤ S.order a) (hQP : Q ⊆ P) (hV : ∀ e ∈ H, ‖T.diff V e‖ < 4 * u) :
    -S.lowOut T u o Q H V =
      (∑ a ∈ L, if S.supp a = Q ∧ T.bondsIn (S.supp a) = H then singleValue S o V a else 0) +
        (2 : 𝕜)⁻¹ * ∑ p ∈ L ×ˢ L,
          if pairSupport S p = Q ∧ pairGraph S T p = H then pairValue S o V p else 0 := by
  have hf : {a | S.order a < 6 ∧ S.supp a ⊆ Q}.Finite :=
    L.finite_toSet.subset fun a ha => (hL a).mpr ⟨ha.1, ha.2.trans hQP⟩
  rw [lowOrder_of_finite_retained S T u ho o Q H V hf hV]
  congr 1
  · rw [tsum_eq_sum (s := L)]
    · apply sum_congr rfl
      intro a ha
      have ha' := (hL a).mp ha
      by_cases hs : S.supp a = Q
      · subst Q
        by_cases hb : S.IsBase {a} <;> simp [singleValue, ha'.1, hb]
      · simp [hs]
    · intro a ha
      split_ifs with h
      · exact (ha ((hL a).mpr ⟨h.1, h.2.2.1 ▸ hQP⟩)).elim
      · rfl
  · congr 1
    rw [tsum_eq_sum (s := L ×ˢ L)]
    · apply sum_congr rfl
      intro p _
      simp only [pairSupport, pairGraph, pairValue]
      split_ifs <;> simp_all
    · intro p hp
      by_cases h : S.order p.1 + S.order p.2 < 6 ∧
          S.supp p.1 ∪ S.supp p.2 = Q ∧
          T.bondsIn (S.supp p.1) ∪ T.bondsIn (S.supp p.2) = H ∧
          ¬ Disjoint (S.supp p.1) (S.supp p.2)
      · have hz := h.1
        have hsub : S.supp p.1 ∪ S.supp p.2 ⊆ P := h.2.1 ▸ hQP
        exact (hp (mem_product.mpr
          ⟨(hL _).mpr ⟨by omega, subset_union_left.trans hsub⟩,
            (hL _).mpr ⟨by omega, subset_union_right.trans hsub⟩⟩)).elim
      · rw [ite_eq_right h]

/-- All low orders gathered into a finite support and graph. -/
theorem gather_lowOrder (u : ℝ) (P : Finset G) (E : Finset (EdgeOf G)) (L : Finset Λ)
    (hL : ∀ a, a ∈ L ↔ S.order a < 6 ∧ S.supp a ⊆ P)
    (ho : ∀ a, 2 ≤ S.order a) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u) :
    -(∑ Q ∈ P.powerset, ∑ H ∈ E.powerset, S.lowOut T u o Q H V) =
      (∑ a ∈ L, if T.bondsIn (S.supp a) ⊆ E then singleValue S o V a else 0) +
        (2 : 𝕜)⁻¹ * ∑ p ∈ L ×ˢ L, if pairGraph S T p ⊆ E then pairValue S o V p else 0 := by
  rw [← sum_neg_distrib]
  simp_rw [← sum_neg_distrib]
  calc
    _ = ∑ Q ∈ P.powerset, ∑ H ∈ E.powerset,
        ((∑ a ∈ L, if S.supp a = Q ∧ T.bondsIn (S.supp a) = H
            then singleValue S o V a else 0) +
          (2 : 𝕜)⁻¹ * ∑ p ∈ L ×ˢ L,
            if pairSupport S p = Q ∧ pairGraph S T p = H then pairValue S o V p else 0) := by
      apply sum_congr rfl
      intro Q hQ
      apply sum_congr rfl
      intro H hH
      exact key_lowOrder S T o V u P Q H L hL ho (mem_powerset.mp hQ)
        (fun e he => hV e (mem_powerset.mp hH he))
    _ = _ := by
      simp_rw [sum_add_distrib, ← mul_sum]
      congr 1
      · simp_rw [sum_comm (s := E.powerset) (t := L)]
        rw [sum_comm]
        apply sum_congr rfl
        intro a ha
        rw [sum_eq_single (S.supp a)]
        · simp [sum_ite_eq, mem_powerset]
        · intro Q _ hQ
          simp [Ne.symm hQ]
        · intro hb
          exact (hb (mem_powerset.mpr ((hL a).mp ha).2)).elim
      · congr 1
        simp_rw [sum_comm (s := E.powerset) (t := L ×ˢ L)]
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have hk : pairSupport S p ⊆ P :=
          union_subset ((hL _).mp h1).2 ((hL _).mp h2).2
        rw [sum_eq_single (pairSupport S p)]
        · simp [sum_ite_eq, mem_powerset]
        · intro Q _ hQ
          simp [Ne.symm hQ]
        · exact fun hb => (hb (mem_powerset.mpr hk)).elim

end

end SigmaModel.WindowRetained
