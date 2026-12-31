module

public import SigmaModel.Proofs.Stable.Free.Bond
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The coordinate exponential series and its summable majorant, L6493–L6495. -/

@[expose] public section

open Finset MvPolynomial

namespace SigmaModel.RotorFree

noncomputable section

/-- One monomial in the multivariate exponential series. -/
def fieldTerm {σ : Type*} (z : σ → ℂ) (a : σ →₀ ℕ) : ℂ :=
  (a.prod fun j m => z j ^ m) / (factorialWeight a : ℂ)

/-- Uniform bound for a field monomial when all field coordinates have norm at most (R). -/
def fieldBound {σ : Type*} (R : ℝ) (a : σ →₀ ℕ) : ℝ :=
  (a.prod fun _ m => R ^ m) / factorialWeight a

theorem fieldBound_nonneg {σ : Type*} {R : ℝ} (hR : 0 ≤ R) (a : σ →₀ ℕ) :
    0 ≤ fieldBound R a := by
  unfold fieldBound Finsupp.prod
  exact div_nonneg (prod_nonneg fun _ _ => pow_nonneg hR _) (factorialWeight_pos a).le

theorem norm_fieldTerm_le {σ : Type*} {z : σ → ℂ} {R : ℝ} (hz : ∀ j, ‖z j‖ ≤ R)
    (a : σ →₀ ℕ) : ‖fieldTerm z a‖ ≤ fieldBound R a := by
  rw [fieldTerm, fieldBound, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (factorialWeight_pos a).le]
  unfold Finsupp.prod
  rw [norm_prod]
  refine div_le_div_of_nonneg_right (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    (factorialWeight_pos a).le
  intro j _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz j) _

private theorem fieldTerm_mul {σ : Type*} (z w : σ → ℂ) (a : σ →₀ ℕ) :
    fieldTerm (fun j => z j * w j) a = (a.prod fun j m => w j ^ m) * fieldTerm z a := by
  simp only [fieldTerm, Finsupp.prod, mul_pow, prod_mul_distrib]
  ring

private theorem fieldTerm_ofReal {σ : Type*} (R : ℝ) (a : σ →₀ ℕ) :
    fieldTerm (fun _ => (R : ℂ)) a = (fieldBound R a : ℂ) := by
  simp [fieldTerm, fieldBound, Finsupp.prod]

private theorem sum_fieldTerm_degree {σ : Type*} [Fintype σ] [DecidableEq σ]
    (z : σ → ℂ) (m : ℕ) :
    ∑ a ∈ (univ : Finset σ).finsuppAntidiag m, fieldTerm z a =
      (∑ j, z j) ^ m / (m.factorial : ℂ) := by
  have h : ((∑ j, X j : MvPolynomial σ ℂ) ^ m) =
      ∑ a ∈ (univ : Finset σ).finsuppAntidiag m, monomial a (a.multinomial : ℂ) := by
    ext a
    rw [coeff_sum_X_pow_of_fintype]
    simp only [coeff_sum, coeff_monomial, sum_ite_eq', mem_finsuppAntidiag',
      subset_univ, and_true]
    split <;> simp
  have h' := congrArg (eval z) h
  simp only [map_pow, map_sum, eval_X, eval_monomial] at h'
  rw [h', sum_div]
  refine sum_congr rfl fun a ha => ?_
  have hd : a.degree = m := (mem_finsuppAntidiag'.mp ha).1
  rw [← hd, ← factorialWeight_mul_multinomial]
  have hm : (a.multinomial : ℂ) ≠ 0 := by
    intro hm
    have hh := factorialWeight_mul_multinomial a
    rw [hm, mul_zero] at hh
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hh.symm
  rw [fieldTerm, mul_comm (a.multinomial : ℂ)]
  exact (mul_div_mul_right _ _ hm).symm

private def degreeEquiv (σ : Type*) [Fintype σ] [DecidableEq σ] :
    (σ →₀ ℕ) ≃ Σ m : ℕ, (univ : Finset σ).finsuppAntidiag m where
  toFun a := ⟨a.degree, ⟨a, mem_finsuppAntidiag'.mpr ⟨rfl, subset_univ _⟩⟩⟩
  invFun a := a.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨m, a, ha⟩
    have hd : a.degree = m := (mem_finsuppAntidiag'.mp ha).1
    subst m
    rfl

private theorem tsum_fieldBound_degree {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : ℝ) (m : ℕ) :
    (∑' a : (univ : Finset σ).finsuppAntidiag m, fieldBound R (a : σ →₀ ℕ)) =
      (∑ _ : σ, R) ^ m / (m.factorial : ℝ) := by
  rw [tsum_fintype]
  change (∑ a ∈ ((univ : Finset σ).finsuppAntidiag m).attach, fieldBound R (a : σ →₀ ℕ)) = _
  rw [sum_attach]
  have h := sum_fieldTerm_degree (fun _ : σ => (R : ℂ)) m
  simp_rw [fieldTerm_ofReal, ← Complex.ofReal_sum, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div] at h
  exact Complex.ofReal_injective h

theorem summable_fieldBound {σ : Type*} [Fintype σ] {R : ℝ} (hR : 0 ≤ R) :
    Summable (fieldBound (σ := σ) R) := by
  classical
  let β (m : ℕ) := ↥((univ : Finset σ).finsuppAntidiag m)
  have hf : Summable (fun a : Σ m, β m => fieldBound R (a.2 : σ →₀ ℕ)) := by
    refine (summable_sigma_of_nonneg
      (fun (a : Σ m, β m) => fieldBound_nonneg hR (a.2 : σ →₀ ℕ))).mpr ?_
    refine ⟨fun m => (hasSum_fintype fun a : β m => fieldBound R (a : σ →₀ ℕ)).summable, ?_⟩
    have hh (m : ℕ) : (∑' a : β m, fieldBound R (a : σ →₀ ℕ)) =
        (∑ _ : σ, R) ^ m / (m.factorial : ℝ) := tsum_fieldBound_degree R m
    simp_rw [hh]
    exact Real.summable_pow_div_factorial _
  exact ((degreeEquiv σ).symm.summable_iff).mp hf

theorem summable_norm_fieldTerm {σ : Type*} [Fintype σ] (z : σ → ℂ) :
    Summable (fun a => ‖fieldTerm z a‖) := by
  classical
  have h (i : σ) : ‖z i‖ ≤ ∑ j, ‖z j‖ := single_le_sum (fun _ _ => norm_nonneg _) (mem_univ i)
  exact (summable_fieldBound (sum_nonneg fun j _ => norm_nonneg (z j))).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_fieldTerm_le h)

theorem tsum_fieldTerm {σ : Type*} [Fintype σ] (z : σ → ℂ) :
    ∑' a, fieldTerm z a = Complex.exp (∑ j, z j) := by
  classical
  rw [← (degreeEquiv σ).symm.tsum_eq (fieldTerm z)]
  let β (m : ℕ) := ↥((univ : Finset σ).finsuppAntidiag m)
  have hs : Summable (fun a : Σ m, β m => fieldTerm z (a.2 : σ →₀ ℕ)) :=
    ((degreeEquiv σ).symm.summable_iff).mpr (summable_norm_fieldTerm z).of_norm
  change (∑' a : Σ m, β m, fieldTerm z (a.2 : σ →₀ ℕ)) = _
  rw [hs.tsum_sigma]
  have hh (m : ℕ) : (∑' a : β m, fieldTerm z (a : σ →₀ ℕ)) =
      (∑ j, z j) ^ m / (m.factorial : ℂ) := by
    rw [tsum_fintype]
    change (∑ a ∈ ((univ : Finset σ).finsuppAntidiag m).attach, fieldTerm z (a : σ →₀ ℕ)) = _
    rw [sum_attach, sum_fieldTerm_degree]
  simp_rw [hh]
  exact (NormedSpace.expSeries_div_hasSum_exp (∑ j, z j)).tsum_eq.trans
    (congrFun Complex.exp_eq_exp_ℂ _).symm

/-- Multiply the coordinate exponential series by a signed spin monomial. -/
theorem tsum_signedMonomial_fieldTerm {V : Type*} [Fintype V] {d : ℕ}
    (z : V × Fin (d + 1) → ℂ) (q : Config V (d + 1)) :
    (∑' a, signedMonomial a q * fieldTerm z a) = Complex.exp (rotorSource z q) := by
  simp_rw [signedMonomial, ← fieldTerm_mul]
  rw [tsum_fieldTerm]
  congr 1
  rw [Fintype.sum_prod_type, rotorSource]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp [signedCoordinate, mul_left_comm, mul_assoc]

end

end SigmaModel.RotorFree
