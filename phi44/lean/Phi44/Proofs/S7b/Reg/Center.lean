module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Removing constants from joint cumulants of order at least two -/

open Finset MeasureTheory
open scoped NNReal

namespace Phi44.Proofs

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem stepReg_cumulant_const (hsplit : PartitionCumulant.eq_zero_of_split.Stmt)
    {k : ℕ} (hk : 2 ≤ k) (F : Fin k → Ω → ℝ) (i : Fin k) (c : ℝ) :
    jointCumulant μ (Function.update F i fun _ => c) = 0 := by
  let G := Function.update F i (fun _ => c)
  change partitionCumulant (fun Q => ∫ ω, ∏ j ∈ Q, G j ω ∂μ) = 0
  refine hsplit (Fin k) (fun Q => ∫ ω, ∏ j ∈ Q, G j ω ∂μ) {i}
    (singleton_nonempty i) ?_ (by simp) ?_
  · intro h
    have hc := congrArg Finset.card h
    simp only [card_singleton, card_univ, Fintype.card_fin] at hc
    omega
  · intro Q
    have he (ω : Ω) : ∏ j ∈ Q ∩ {i}, G j ω = ∏ _j ∈ Q ∩ {i}, c := by
      refine prod_congr rfl fun j hj => ?_
      have hj' : j = i := mem_singleton.mp (mem_inter.mp hj).2
      subst j
      exact congrFun (Function.update_self i (fun _ => c) F) ω
    have hp : (fun ω => ∏ j ∈ Q, G j ω) =
        fun ω => (∏ _j ∈ Q ∩ {i}, c) * ∏ j ∈ Q \ {i}, G j ω := by
      funext ω
      rw [← he ω]
      exact (prod_inter_mul_prod_sdiff Q {i} (fun j => G j ω)).symm
    rw [hp, integral_const_mul]
    simp only [he, integral_const, probReal_univ, one_smul]

/-- Joint cumulants of order at least two are invariant under adding a
possibly different constant to each argument (paper lines 1359 and 1534). -/
public theorem stepReg_cumulant_add_consts (hlin : JointCumulant.multilinear.Stmt)
    (hsplit : PartitionCumulant.eq_zero_of_split.Stmt) {k : ℕ} (hk : 2 ≤ k)
    (F : Fin k → Ω → ℝ) (c : Fin k → ℝ)
    (hF : ∀ i, ∀ p : ℝ≥0, MemLp (F i) p μ) :
    jointCumulant μ (fun i ω => F i ω + c i) = jointCumulant μ F := by
  let G (s : Finset (Fin k)) (i : Fin k) (ω : Ω) := if i ∈ s then F i ω + c i else F i ω
  have hG (s : Finset (Fin k)) (i : Fin k) (p : ℝ≥0) : MemLp (G s i) p μ := by
    by_cases hi : i ∈ s
    · rw [show G s i = F i + fun _ => c i by
        funext ω
        rw [Pi.add_apply]
        simp only [G, hi, ite_true]]
      exact (hF i p).add (memLp_const (c i))
    · simpa only [G, ite_eq_right hi] using hF i p
  have h (s : Finset (Fin k)) : jointCumulant μ (G s) = jointCumulant μ F := by
    induction s using Finset.induction_on with
    | empty => simp only [G, notMem_empty, ite_false]
    | insert i s hi ih =>
      have hin : G (insert i s) = Function.update (G s) i (fun ω => 1 * F i ω + c i) := by
        funext j ω
        by_cases hj : j = i
        · subst j
          simp only [G, mem_insert_self, ite_true, Function.update_self, one_mul]
        · simp only [G, mem_insert, hj, false_or, Function.update_of_ne hj]
      have hout : Function.update (G s) i (F i) = G s := by
        have he : F i = G s i := by
          funext ω
          simp only [G, hi, ite_false]
        rw [he, Function.update_eq_self]
      rw [hin, hlin Ω μ k (G s) i (F i) (fun _ => c i) 1 (hG s) (hF i)
        (fun _ => memLp_const _), hout, stepReg_cumulant_const hsplit hk (G s) i (c i),
        one_mul, add_zero, ih]
  simpa only [G, mem_univ, ite_true] using h univ

end Phi44.Proofs
