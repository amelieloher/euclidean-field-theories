module

public import SigmaModel.Statements.Entropy.Analytic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Triangular moment polynomial
P2:L5353, L5370, using the partition coefficients from Paper 1.
-/

public section

open Finset MeasureTheory MvPolynomial

namespace SigmaModel
namespace EntropyCumulant

private theorem top_parts {m : ℕ} (hm : 0 < m) :
    (⊤ : Finpartition (univ : Finset (Fin m))).parts = {univ} := by
  apply Subset.antisymm (Finpartition.parts_top_subset _)
  have hn : (univ : Finset (Fin m)) ≠ ∅ := by
    intro h
    have he := congrArg Finset.card h
    simp at he
    omega
  obtain ⟨B, hB⟩ := (⊤ : Finpartition (univ : Finset (Fin m))).parts_nonempty hn
  obtain rfl := mem_singleton.mp (Finpartition.parts_top_subset _ hB)
  exact singleton_subset_iff.mpr hB

private theorem proper_block {m : ℕ}
    (P : Finpartition (univ : Finset (Fin m))) (hP : P ≠ ⊤)
    {B : Finset (Fin m)} (hB : B ∈ P.parts) : B.card < m := by
  have hn : B ≠ univ := by
    intro he
    subst B
    apply hP
    apply Finpartition.ext
    rw [top_parts (by
      have hh := card_pos.mpr (P.nonempty_of_mem_parts hB)
      simpa using hh)]
    ext C
    simp only [mem_singleton]
    refine ⟨fun hC => ?_, fun h => h ▸ hB⟩
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
    exact P.eq_of_mem_parts hC hB hx (mem_univ x)
  simpa using card_lt_card (ssubset_of_subset_of_ne (subset_univ B) hn)

private noncomputable def blockVar {m : ℕ} (B : Finset (Fin m)) :
    MvPolynomial (Fin (m - 1)) ℝ :=
  if h : B.card - 1 < m - 1 then X ⟨B.card - 1, h⟩ else 0

private theorem blockVar_eq {m : ℕ} {B : Finset (Fin m)}
    (h₁ : 0 < B.card) (h₂ : B.card < m) :
    blockVar B = X ⟨B.card - 1, by omega⟩ := by
  simp [blockVar, show B.card - 1 < m - 1 by omega]

private theorem blockVar_homogeneous {m : ℕ}
    (P : Finpartition (univ : Finset (Fin m))) (hP : P ≠ ⊤) :
    IsWeightedHomogeneous (fun i : Fin (m - 1) => i.val + 1)
      (∏ B ∈ P.parts, blockVar B) m := by
  have hsum : ∑ B ∈ P.parts, B.card = m := by simpa using P.sum_card_parts
  have hp : IsWeightedHomogeneous (fun i : Fin (m - 1) => i.val + 1)
      (∏ B ∈ P.parts, blockVar B) (∑ B ∈ P.parts, B.card) := by
    apply IsWeightedHomogeneous.prod
    intro B hB
    have h₁ := card_pos.mpr (P.nonempty_of_mem_parts hB)
    have h₂ := proper_block P hP hB
    rw [blockVar_eq h₁ h₂]
    have h := isWeightedHomogeneous_X ℝ (fun i : Fin (m - 1) => i.val + 1)
      ⟨B.card - 1, by omega⟩
    simpa [Nat.sub_add_cancel h₁] using h
  rw [hsum] at hp
  exact hp

end EntropyCumulant

theorem EntropyCumulantTriangular.proof : EntropyCumulantTriangular.Stmt := by
  classical
  intro m hm
  let U := (univ : Finset (Finpartition (univ : Finset (Fin m)))).erase ⊤
  let c (P : Finpartition (univ : Finset (Fin m))) : ℝ :=
    (-1) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ)
  let Q := ∑ P ∈ U, C (c P) * ∏ B ∈ P.parts, EntropyCumulant.blockVar B
  refine ⟨Q, ?_, ?_⟩
  · have hh : IsWeightedHomogeneous (fun i : Fin (m - 1) => i.val + 1) Q m := by
      apply IsWeightedHomogeneous.sum
      intro P hP
      exact (EntropyCumulant.blockVar_homogeneous P (ne_of_mem_erase hP)).C_mul _
    intro a ha
    have h := hh (mem_support_iff.mp ha)
    simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, mul_comm] using h
  · intro Ω _ μ _ f _ _
    unfold Bg.jointCumulant
    rw [← sum_erase_add _ _ (mem_univ
      (⊤ : Finpartition (univ : Finset (Fin m)))), EntropyCumulant.top_parts hm]
    simp only [card_singleton, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, one_mul, prod_singleton, prod_const, card_univ, Fintype.card_fin]
    rw [add_comm]
    congr 1
    simp only [Q, map_sum, map_mul, eval_C, map_prod]
    apply sum_congr rfl
    intro P hP
    unfold c
    congr 1
    apply prod_congr rfl
    intro B hB
    have hp := EntropyCumulant.proper_block P (ne_of_mem_erase hP) hB
    have hb := card_pos.mpr (P.nonempty_of_mem_parts hB)
    rw [EntropyCumulant.blockVar_eq hb hp, eval_X]
    simp [Nat.sub_add_cancel hb]

end SigmaModel
