module

public import Phi44.Defs.S7b.JointCumulant
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Split
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Centering and bounding the one-site posterior cumulants in Step 1 of
the shooting proof. -/

namespace Phi44.Proofs

open Finset MeasureTheory
open scoped NNReal

private theorem shooting_cumulant_const_factor {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : ℕ} (hl : 2 ≤ l)
    (F : Fin l → Ω → ℝ) (i : Fin l) (c : ℝ) :
    jointCumulant μ (Function.update F i (fun _ => c)) = 0 := by
  let G := Function.update F i (fun _ => c)
  let m (Q : Finset (Fin l)) := ∫ x, ∏ j ∈ Q, G j x ∂μ
  change partitionCumulant m = 0
  refine partitionCumulantEqZeroOfSplit _ m {i} (singleton_nonempty i) ?_ ?_ ?_
  · intro hi
    have hc := congrArg card hi
    simp only [card_singleton, card_univ, Fintype.card_fin] at hc
    omega
  · simp [m]
  · intro Q
    have hconst : ∀ x : Ω, ∏ j ∈ Q ∩ {i}, G j x = if i ∈ Q then c else 1 := by
      intro x
      by_cases hi : i ∈ Q
      · rw [inter_singleton_of_mem hi, prod_singleton, ite_eq_left hi]
        simp [G]
      · rw [inter_singleton_of_notMem hi, prod_empty, ite_eq_right hi]
    have hprod (x : Ω) : ∏ j ∈ Q, G j x =
        (if i ∈ Q then c else 1) * ∏ j ∈ Q \ {i}, G j x := by
      rw [← prod_inter_mul_prod_sdiff Q {i} (fun j => G j x), hconst]
    simp_rw [m, hconst]
    rw [show (fun x => ∏ j ∈ Q, G j x) =
      fun x => (if i ∈ Q then c else 1) * ∏ j ∈ Q \ {i}, G j x from funext hprod,
      integral_const_mul]
    simp

/-- Subtracting a constant from any selected factor leaves a cumulant of
order at least two unchanged. -/
public theorem shooting_cumulant_center {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : ℕ} (hl : 2 ≤ l)
    (F : Fin l → Ω → ℝ) (S : Finset (Fin l)) (c : Fin l → ℝ)
    (hF : ∀ j, ∀ p : ℝ≥0, MemLp (F j) p μ) :
    jointCumulant μ (fun j x => F j x - if j ∈ S then c j else 0) = jointCumulant μ F := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    let G (j : Fin l) (x : Ω) := F j x - if j ∈ S then c j else 0
    have hG (j : Fin l) (p : ℝ≥0) : MemLp (G j) p μ :=
      (hF j p).sub (memLp_const (if j ∈ S then c j else 0))
    have hchange : (fun j x => F j x - if j ∈ insert i S then c j else 0) =
        Function.update G i (fun x => 1 * G i x + (-c i)) := by
      funext j x
      by_cases hj : j = i
      · subst j
        simp [G, hi, sub_eq_add_neg]
      · simp [G, hj]
    rw [hchange, jointCumulantMultilinear Ω μ l G i (G i) (fun _ => -c i) 1
      hG (hG i) (fun _ => memLp_const _), Function.update_eq_self,
      shooting_cumulant_const_factor hl, one_mul, add_zero]
    exact ih

/-- A product bound for all subset moments gives a cumulant bound with
one weight per factor. The coefficient is independent of the measure
and of the weights. -/
public theorem shooting_cumulant_bound (l : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Fin l → Ω → ℝ) (w : Fin l → ℝ)
    (C : ℝ) (_hM : HasJointMoments μ F)
    (h : ∀ P : Finset (Fin l), |∫ x, ∏ i ∈ P, F i x ∂μ| ≤ C * ∏ i ∈ P, w i) :
    |jointCumulant μ F| ≤
      (∑ π : Finpartition (univ : Finset (Fin l)), (π.parts.card - 1).factorial * C ^ π.parts.card) *
        ∏ i, w i := by
  classical
  unfold jointCumulant
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro π _
  have hprod :
      (∏ P ∈ π.parts, ∏ i ∈ P, w i) = ∏ i, w i := by
    simpa only [id_eq, π.biUnion_parts] using (prod_biUnion (f := w) π.disjoint).symm
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_prod]
  calc
    _ ≤ (↑(π.parts.card - 1).factorial : ℝ) * ∏ P ∈ π.parts, C * ∏ i ∈ P, w i :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => h P))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, hprod, mul_assoc]

end Phi44.Proofs
