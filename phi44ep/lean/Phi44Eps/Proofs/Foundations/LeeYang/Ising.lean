module

public import Phi44Eps.Proofs.S5.Signs.SignSum
public import Mathlib.Analysis.Complex.Exponential
import Phi44Eps.Proofs.Foundations.LeeYang.Contraction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The theorem of Lee and Yang for signs in complex fields

Background F7 (`Phi44Eps.LeeYangZeros.Stmt`; paper `paper/phi44eps.tex`, line 831).

`sum_signWeight_mul_exp_ne_zero`: for couplings that are nonnegative off the diagonal and fields `h(x) ∈ ℂ` with `Re h(x) > 0`, the sum
`∑_s exp(½⟨s,Js⟩ + ⟨h,s⟩)` over the sign vectors is not zero. The ordered pairs of sites are added one at a time; each carries half its coupling. The entries on the
diagonal contribute a constant factor.

Ported from the formalization of the four-dimensional model, `archive/v1/Phi44/LeeYang/Ising.lean`, with sign vectors in `X → ℤˣ` and arbitrary entries on the diagonal.
-/

public section

namespace Phi44Eps.Proofs.LeeYang

open Finset Signs

variable {X : Type*} [Fintype X]

private def fieldMonomial (z : X → ℂ) (e : X → ℤˣ) : ℂ :=
  ∏ i, if e i = 1 then 1 else z i

variable [DecidableEq X]

private noncomputable def evaluate (W : (X → ℤˣ) → ℂ) (z : X → ℂ) : ℂ :=
  ∑ e, W e * fieldMonomial z e

private noncomputable def slice (W : (X → ℤˣ) → ℂ) (z : X → ℂ)
    (i j : X) (b c : ℤˣ) : ℂ :=
  ∑ e : X → ℤˣ, if e i = b ∧ e j = c then
    W e * ∏ k ∈ (univ.erase i).erase j, (if e k = 1 then 1 else z k) else 0

private theorem fieldMonomial_split (z : X → ℂ) (e : X → ℤˣ)
    {i j : X} (hij : i ≠ j) (u v : ℂ) :
    fieldMonomial (Function.update (Function.update z i u) j v) e =
      (∏ k ∈ (univ.erase i).erase j, (if e k = 1 then 1 else z k)) *
        (if e i = 1 then 1 else u) * (if e j = 1 then 1 else v) := by
  let f (k : X) := if e k = 1 then 1 else Function.update (Function.update z i u) j v k
  change (∏ k, f k) = _
  rw [← prod_erase_mul _ f (mem_univ i), ← prod_erase_mul _ f (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have he : (∏ k ∈ (univ.erase i).erase j, f k) =
      ∏ k ∈ (univ.erase i).erase j, (if e k = 1 then 1 else z k) := by
    refine prod_congr rfl fun k hk => ?_
    have hj := (mem_erase.mp hk).1
    have hi := (mem_erase.mp (mem_erase.mp hk).2).1
    simp only [f, Function.update_of_ne hj, Function.update_of_ne hi]
  rw [he]
  simp only [f, Function.update_of_ne hij, Function.update_self]
  ring

private theorem evaluate_bond_slice (W : (X → ℤˣ) → ℂ)
    (z : X → ℂ) {i j : X} (hij : i ≠ j) (u v t : ℂ) :
    evaluate (fun e => W e * if e i = e j then 1 else t)
        (Function.update (Function.update z i u) j v) =
      slice W z i j 1 1 + (t * slice W z i j (-1) 1) * u +
        (t * slice W z i j 1 (-1) + slice W z i j (-1) (-1) * u) * v := by
  simp only [evaluate, slice, fieldMonomial_split z _ hij u v, add_mul, mul_sum,
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases Int.units_eq_one_or (e i) with hi | hi <;> rcases Int.units_eq_one_or (e j) with hj | hj <;> simp [hi, hj] <;> ring

private theorem evaluate_addBond_ne_zero (W : (X → ℤˣ) → ℂ)
    (hW : ∀ z : X → ℂ, (∀ i, ‖z i‖ < 1) → evaluate W z ≠ 0)
    (i j : X) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : i ≠ j → t ≤ 1) (z : X → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    evaluate (fun e => W e * if e i = e j then 1 else (t : ℂ)) z ≠ 0 := by
  by_cases hij : i = j
  · subst j
    simpa only [ite_true, mul_one] using hW z hz
  have hslice (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
      slice W z i j 1 1 + slice W z i j (-1) 1 * u +
        (slice W z i j 1 (-1) + slice W z i j (-1) (-1) * u) * v ≠ 0 := by
    have hup : ∀ k, ‖Function.update (Function.update z i u) j v k‖ < 1 := by
      intro k
      by_cases hj : k = j
      · simpa only [hj, Function.update_self] using hv
      by_cases hi : k = i
      · subst k
        simpa only [Function.update_of_ne hj, Function.update_self] using hu
      simpa only [Function.update_of_ne hj, Function.update_of_ne hi] using hz k
    have he := evaluate_bond_slice W z hij u v 1
    simp only [ite_self, mul_one, one_mul] at he
    rw [← he]
    exact hW _ hup
  have he := evaluate_bond_slice W z hij (z i) (z j) (t : ℂ)
  rw [Function.update_eq_self, Function.update_eq_self] at he
  rw [he]
  exact add_ferromagnetic_bond_ne_zero ht₀ (ht₁ hij) hslice (hz i) (hz j)

private noncomputable def bondWeight (J : Matrix X X ℝ) (s : Finset (X × X))
    (e : X → ℤˣ) : ℂ :=
  ∏ p ∈ s, (if e p.1 = e p.2 then 1 else (Real.exp (-J p.1 p.2) : ℂ))

private theorem evaluate_bondWeight_ne_zero (J : Matrix X X ℝ) (hJ : ∀ i j, i ≠ j → 0 ≤ J i j)
    (s : Finset (X × X)) (z : X → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    evaluate (bondWeight J s) z ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [bondWeight, prod_empty, evaluate, one_mul, fieldMonomial]
    rw [← Fintype.prod_sum (fun i (b : ℤˣ) => if b = 1 then 1 else z i)]
    simp only [sum_sign, ↓reduceIte, show ((-1 : ℤˣ) = 1) = False by decide]
    apply prod_ne_zero_iff.mpr
    intro i _ he
    have he' : ‖z i‖ = 1 := by rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one]
    exact (hz i).ne he'
  | insert p s hp ih =>
    have he : bondWeight J (insert p s) = fun e =>
        bondWeight J s e * (if e p.1 = e p.2 then 1 else (Real.exp (-J p.1 p.2) : ℂ)) := by
      funext e
      rw [bondWeight, prod_insert hp, mul_comm]
      rfl
    rw [he]
    exact evaluate_addBond_ne_zero (bondWeight J s) ih p.1 p.2
      (Real.exp_pos _).le (fun hne => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hJ _ _ hne))) z hz

omit [DecidableEq X] in
private theorem ferroExponent_split (J : Matrix X X ℝ) (e : X → ℤˣ) :
    ferroExponent J 0 (signField 1 e) =
      (∑ i, ∑ j, J i j) / 2 + ∑ p : X × X, if e p.1 = e p.2 then 0 else -J p.1 p.2 := by
  rw [ferroExponent, Fintype.sum_prod_type, Finset.sum_div, Finset.sum_div]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  simp_rw [Finset.sum_div]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [signField_one_apply, signField_one_apply]
  rcases Int.units_eq_one_or (e i) with hi | hi <;> rcases Int.units_eq_one_or (e j) with hj | hj <;> simp [hi, hj] <;> ring

omit [DecidableEq X] in
private theorem field_split (h : X → ℂ) (e : X → ℤˣ) :
    (∑ i, h i * ((e i : ℤ) : ℂ)) = (∑ i, h i) + ∑ i, if e i = 1 then 0 else -2 * h i := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (e i) with hi | hi <;> simp [hi]
  ring

/-- **The theorem of Lee and Yang** with a complex field `h(x)`, `Re h(x) > 0`, at every site. -/
theorem sum_signWeight_mul_exp_ne_zero (J : Matrix X X ℝ) (hJ : ∀ i j, i ≠ j → 0 ≤ J i j)
    (h : X → ℂ) (hh : ∀ i, 0 < (h i).re) :
    (∑ e : X → ℤˣ, (signWeight 1 J 0 e : ℂ) * Complex.exp (∑ i, h i * ((e i : ℤ) : ℂ))) ≠ 0 := by
  let z (i : X) := Complex.exp (-2 * h i)
  have hz (i : X) : ‖z i‖ < 1 := by
    dsimp only [z]
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.mul_re]
    norm_num
    linarith only [hh i]
  let K := Complex.exp (((∑ i, ∑ j, J i j) / 2 : ℝ) + ∑ i, h i)
  have hterm (e : X → ℤˣ) :
      (signWeight 1 J 0 e : ℂ) * Complex.exp (∑ i, h i * ((e i : ℤ) : ℂ)) =
      K * (bondWeight J univ e * fieldMonomial z e) := by
    rw [signWeight, Complex.ofReal_exp, ← Complex.exp_add, ferroExponent_split, field_split, Complex.ofReal_add]
    rw [add_add_add_comm, Complex.exp_add]
    congr 1
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_sum, Complex.ofReal_prod,
      Complex.exp_sum, bondWeight, fieldMonomial]
    congr 1
    · exact prod_congr rfl fun p _ => by split <;> simp [*]
    · exact prod_congr rfl fun i _ => by split <;> simp [z]
  simp_rw [hterm]
  rw [← mul_sum]
  exact mul_ne_zero (Complex.exp_ne_zero _) (evaluate_bondWeight_ne_zero J hJ univ z hz)

end Phi44Eps.Proofs.LeeYang
