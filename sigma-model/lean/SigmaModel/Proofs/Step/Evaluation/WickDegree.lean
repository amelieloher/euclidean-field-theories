module

public import SigmaModel.Statements.Step.Evaluation
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! StepEvaluation, the finite degree of the polynomial Wick operations (L1930–L1960). -/

public section

namespace SigmaModel.StepEvaluation

open Classical

private theorem deriv_degree {α : Type} (s : α) (p : MvPolynomial α ℝ) :
    (MvPolynomial.pderiv s p).totalDegree ≤ p.totalDegree := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have hc : p.coeff (m + Finsupp.single s 1) ≠ 0 := by
    intro hz
    have h := MvPolynomial.mem_support_iff.mp hm
    simp [MvPolynomial.coeff_pderiv, hz] at h
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index] at h
  · exact (Nat.le_add_right _ _).trans h
  · rfl

private theorem sum_degree {α ι : Type} (S : Finset ι) (p : ι → MvPolynomial α ℝ)
    (d : ℕ) (h : ∀ i ∈ S, (p i).totalDegree ≤ d) :
    (∑ i ∈ S, p i).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le h)

private theorem join_degree {X X' : Type} (C : X → X → ℝ)
    (s t : Sym2 (Leg X X')) : (letterJoin C s t).totalDegree ≤ 1 := by
  induction s using Sym2.inductionOn with
  | _ a b =>
    induction t using Sym2.inductionOn with
    | _ c d =>
      have hl (u v : Leg X X') : (letterPoly u v).totalDegree ≤ 1 := by
        cases u <;> cases v <;> simp [letterPoly]
      simp only [letterJoin, Sym2.lift₂_mk]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_add _ _).trans
        apply max_le
        · apply (MvPolynomial.totalDegree_add _ _).trans
          exact max_le ((MvPolynomial.totalDegree_smul_le _ _).trans (hl b d))
            ((MvPolynomial.totalDegree_smul_le _ _).trans (hl b c))
        · exact (MvPolynomial.totalDegree_smul_le _ _).trans (hl a d)
      · exact (MvPolynomial.totalDegree_smul_le _ _).trans (hl a c)

private theorem heat_degree {X X' : Type} (n : ℕ) (C : X → X → ℝ)
    (p : MvPolynomial (Sym2 (Leg X X')) ℝ) :
    (gramHeat n C p).totalDegree ≤ p.totalDegree + 1 := by
  classical
  unfold gramHeat
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · apply sum_degree
    intro s hs
    exact ((MvPolynomial.totalDegree_smul_le _ _).trans (deriv_degree s p)).trans (Nat.le_succ _)
  · apply (MvPolynomial.totalDegree_smul_le _ _).trans
    apply sum_degree
    intro s hs
    apply sum_degree
    intro t ht
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hd := (deriv_degree s (MvPolynomial.pderiv t p)).trans (deriv_degree t p)
    have hj := join_degree C s t
    omega

private theorem iterate_degree {X X' : Type} (n : ℕ) (C : X → X → ℝ)
    (p : MvPolynomial (Sym2 (Leg X X')) ℝ) (k : ℕ) :
    ((gramHeat n C)^[k] p).totalDegree ≤ p.totalDegree + k := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Function.iterate_succ_apply']
    exact (heat_degree n C _).trans (by omega)

private theorem outer_degree {X X' : Type} (p : MvPolynomial (Sym2 (Leg X X')) ℝ) :
    (MvPolynomial.aeval (fun s => if IsOuter s then
      (MvPolynomial.X s : MvPolynomial (Sym2 (Leg X X')) ℝ) else 0) p).totalDegree
      ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply sum_degree
  intro m hm
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun s _ => ?_).trans (MvPolynomial.le_totalDegree hm)
  change ((if IsOuter s then (MvPolynomial.X s : MvPolynomial _ ℝ) else 0) ^
    m s).totalDegree ≤ m s
  split
  · rw [MvPolynomial.totalDegree_X_pow]
  · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)

theorem polyMean_degree {X X' : Type} (n : ℕ) (C : X → X → ℝ)
    (p : MvPolynomial (Sym2 (Leg X X')) ℝ) :
    (polyMean n C p).totalDegree ≤ 2 * p.totalDegree := by
  classical
  unfold polyMean
  apply (outer_degree _).trans
  apply sum_degree
  intro k hk
  have h := Finset.mem_range.mp hk
  exact (MvPolynomial.totalDegree_smul_le _ _).trans ((iterate_degree n C p k).trans (by omega))

end SigmaModel.StepEvaluation
