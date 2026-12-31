module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import YMFlow.M1.Proofs.Fe.Mono

public section

namespace YMFlow.M1.Fe

open MvPolynomial

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

/-- The Fréchet derivative of a polynomial function: `Σ_i (∂_i P)(v) dv_i`. -/
theorem hasFDerivAt_eval (P : MvPolynomial ρ ℝ) (v : ρ → ℝ) :
    HasFDerivAt (fun v : ρ → ℝ => eval v P)
      (∑ i, (eval v (pderiv i P)) • (ContinuousLinearMap.proj i : (ρ → ℝ) →L[ℝ] ℝ)) v := by
  induction P using MvPolynomial.induction_on generalizing v with
  | C a => simpa using hasFDerivAt_const a v
  | add P Q hP hQ =>
    have h := HasFDerivAt.add (hP v) (hQ v)
    simp only [map_add]
    refine HasFDerivAt.congr_fderiv h ?_
    simp [Finset.sum_add_distrib, add_smul]
  | mul_X P j hP =>
    have h := HasFDerivAt.mul (hP v) (hasFDerivAt_apply j v)
    simp only [map_mul, eval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    refine HasFDerivAt.congr_fderiv h ?_
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    have hx : ∀ x, eval v ((Pi.single x (1 : MvPolynomial ρ ℝ) : ρ → MvPolynomial ρ ℝ) j) = if j = x then 1 else 0 :=
      fun x => by by_cases h : j = x <;> simp [h]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => by ring)

theorem hasDerivAt_eval_line (P : MvPolynomial ρ ℝ) (v w : ρ → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => eval (v + t • w) P)
      (∑ i, w i * eval (v + t • w) (pderiv i P)) t := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • w) w t := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id t) w).const_add v
  have := HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_eval P (v + t • w)) h1
  refine HasDerivAt.congr_deriv this ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_comm]

/-- Mean value formula: `P(v + w) - P(v) = Σ_i w_i (∂_iP)(v + c w)` for some `c ∈ (0,1)`. -/
theorem exists_mean_value (P : MvPolynomial ρ ℝ) (v w : ρ → ℝ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      eval (v + w) P - eval v P = ∑ i, w i * eval (v + c • w) (pderiv i P) := by
  have hd := hasDerivAt_eval_line P v w
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => eval (v + t • w) P)
    (fun t => ∑ i, w i * eval (v + t • w) (pderiv i P)) zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
  refine ⟨c, hc.1, hc.2, ?_⟩
  simpa using h.symm

/-! ### The `ℓ¹` norm of the coefficients of derivatives -/

omit [Fintype ρ] [DecidableEq ρ] in
theorem l1_add_le (P Q : MvPolynomial ρ ℝ) : l1 (P + Q) ≤ l1 P + l1 Q := by
  classical
  unfold l1
  have hs : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  calc ∑ s ∈ (P + Q).support, |(P + Q).coeff s|
      ≤ ∑ s ∈ P.support ∪ Q.support, |(P + Q).coeff s| :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _
    _ ≤ ∑ s ∈ P.support ∪ Q.support, (|P.coeff s| + |Q.coeff s|) :=
        Finset.sum_le_sum fun s _ => by rw [coeff_add]; exact abs_add_le _ _
    _ = ∑ s ∈ P.support ∪ Q.support, |P.coeff s| + ∑ s ∈ P.support ∪ Q.support, |Q.coeff s| :=
        Finset.sum_add_distrib
    _ = l1 P + l1 Q := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun s _ hs => by
            simpa using hs).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun s _ hs => by
            simpa using hs).symm

omit [Fintype ρ] [DecidableEq ρ] in
theorem l1_monomial_le (s : ρ →₀ ℕ) (c : ℝ) : l1 (monomial s c) ≤ |c| := by
  classical
  unfold l1
  by_cases hc : c = 0
  · simp [hc]
  · rw [support_monomial, if_neg hc]; simp only [Finset.sum_singleton, coeff_monomial, if_true]; exact le_rfl

omit [Fintype ρ] [DecidableEq ρ] in
theorem l1_zero : l1 (0 : MvPolynomial ρ ℝ) = 0 := by simp [l1]

omit [Fintype ρ] [DecidableEq ρ] in
theorem l1_sum_monomial_le {κ : Type} (T : Finset κ) (s : κ → ρ →₀ ℕ) (c : κ → ℝ) :
    l1 (∑ k ∈ T, monomial (s k) (c k)) ≤ ∑ k ∈ T, |c k| := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert k T hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (l1_add_le _ _).trans (add_le_add (l1_monomial_le _ _) ih)

omit [Fintype ρ] [DecidableEq ρ] in
theorem l1_pderiv_le (p : ρ) (P : MvPolynomial ρ ℝ) :
    l1 (pderiv p P) ≤ ∑ s ∈ P.support, |P.coeff s| * (s p : ℝ) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp_rw [pderiv_monomial]
  refine (l1_sum_monomial_le _ _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [abs_mul, Nat.abs_cast]

omit [Fintype ρ] [DecidableEq ρ] in
theorem l1_pderiv2_le (p q : ρ) (P : MvPolynomial ρ ℝ) :
    l1 (pderiv q (pderiv p P)) ≤ ∑ s ∈ P.support, |P.coeff s| * ((s p : ℝ) * (s q : ℝ)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  simp_rw [pderiv_monomial]
  refine (l1_sum_monomial_le _ _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (abs_nonneg _)
  have : ((s - Finsupp.single p 1 : ρ →₀ ℕ) q) ≤ s q := by rw [Finsupp.tsub_apply]; exact Nat.sub_le _ _
  exact_mod_cast this

end YMFlow.M1.Fe
