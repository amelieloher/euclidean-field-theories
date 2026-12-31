module

public import Phi44Eps.Statements.S5.Currents
import Phi44Eps.Proofs.S5.Signs.Series
import Phi44Eps.Proofs.S5.Signs.SignSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units

/-!
# Moments of signs as sums over currents

Paper `paper/phi44eps.tex`, lines 772–776 (e.ferro.current). The energy of a sign vector is the diagonal constant plus a sum over the bonds; the exponential series of each
bond gives a sum over currents, and `∑_{u=±1} u^n = 2·1{n even}` at each site selects the currents with the right sources.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open Signs

/-- Each pair of distinct sites has exactly two orders. -/
private theorem sum_bonds {X : Type*} [Fintype X] [DecidableEq X] (F : Sym2 X → ℝ) :
    (∑ e : Bond X, F e.1) = (∑ p : X × X with p.1 ≠ p.2, F s(p.1, p.2)) / 2 := by
  let S : Finset (Sym2 X) := {e | ¬ e.IsDiag}
  have he (e : Sym2 X) (h : e ∈ S) : ∑ p : X × X with s(p.1, p.2) = e, F e = 2 * F e := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := mt Sym2.mk_isDiag_iff.mpr (mem_filter.mp h).2
      have hf : ({p : X × X | s(p.1, p.2) = s(a, b)} : Finset (X × X)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp
      rw [hf, sum_pair (by simp [hab]), two_mul]
  have h := sum_fiberwise_eq_sum_filter' (univ : Finset (X × X)) S (fun p => s(p.1, p.2)) F
  have hf : (univ.filter fun p : X × X => s(p.1, p.2) ∈ S) = univ.filter fun p : X × X => p.1 ≠ p.2 := by
    ext p
    simp [S]
  rw [hf, sum_congr rfl he, ← mul_sum] at h
  rw [← h, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  exact (sum_subtype S (by simp [S]) F).symm

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The product of the signs at the two ends of a pair of distinct sites. -/
private def endSign (s : X → ℤˣ) (e : Sym2 X) : ℝ := ∏ x, if x ∈ e then ((s x : ℤ) : ℝ) else 1

private theorem endSign_mk (s : X → ℤˣ) {u v : X} (h : u ≠ v) : endSign s s(u, v) = ((s u : ℤ) : ℝ) * ((s v : ℤ) : ℝ) := by
  have hf : ({x | x ∈ s(u, v)} : Finset X) = {u, v} := by
    ext x
    simp
  rw [endSign, ← prod_filter, hf, prod_pair h]

/-- The exponent of a sign vector is the diagonal constant plus the sum over the bonds. -/
private theorem ferroExponent_signs {J : Matrix X X ℝ} (hJ : J.IsSymm) (s : X → ℤˣ) :
    ferroExponent J 0 (signField 1 s) = (∑ v, J v v) / 2 + ∑ e : Bond X, bondCoupling J e * endSign s e.1 := by
  have hb := sum_bonds fun e : Sym2 X =>
    Sym2.lift ⟨fun u v => (J u v + J v u) / 2, fun u v => by ring⟩ e * endSign s e
  have hoff : (∑ p : X × X with p.1 ≠ p.2, Sym2.lift ⟨fun u v => (J u v + J v u) / 2, fun u v => by ring⟩ s(p.1, p.2) * endSign s s(p.1, p.2)) =
      ∑ p : X × X with p.1 ≠ p.2, J p.1 p.2 * signField 1 s p.1 * signField 1 s p.2 := by
    refine sum_congr rfl fun p hp => ?_
    have h : J p.2 p.1 = J p.1 p.2 := hJ.apply p.1 p.2
    rw [endSign_mk s (mem_filter.1 hp).2, signField_one_apply, signField_one_apply]
    change (J p.1 p.2 + J p.2 p.1) / 2 * _ = _
    rw [h]
    ring
  have hdiag : (∑ p : X × X with ¬ p.1 ≠ p.2, J p.1 p.2 * signField 1 s p.1 * signField 1 s p.2) = ∑ v, J v v := by
    have hd : ({p : X × X | ¬ p.1 ≠ p.2} : Finset (X × X)) = univ.image fun v => (v, v) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [hd, sum_image fun a _ b _ h => congrArg Prod.fst h]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_assoc, signField_mul_self zero_le_one, mul_one]
  have hall : ∑ x, ∑ y, J x y * signField 1 s x * signField 1 s y =
      (∑ p : X × X with p.1 ≠ p.2, J p.1 p.2 * signField 1 s p.1 * signField 1 s p.2) + ∑ v, J v v := by
    rw [← hdiag, sum_filter_add_sum_filter_not, Fintype.sum_prod_type]
  have hb' : ∑ e : Bond X, bondCoupling J e * endSign s e.1 =
      (∑ p : X × X with p.1 ≠ p.2, J p.1 p.2 * signField 1 s p.1 * signField 1 s p.2) / 2 := by
    rw [← hoff, ← hb]
    rfl
  rw [ferroExponent, hall, hb']
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  ring

/-- The term of a current in the exponential series: its weight times the signs to the powers `∑_{e ∋ x} k_e`. -/
private theorem prod_bond_term (J : Matrix X X ℝ) (s : X → ℤˣ) (k : Current X) :
    ∏ e : Bond X, (bondCoupling J e * endSign s e.1) ^ k e / (k e).factorial = k.weight J * ∏ v, ((s v : ℤ) : ℝ) ^ k.degree v := by
  have hs : ∏ e : Bond X, endSign s e.1 ^ k e = ∏ v, ((s v : ℤ) : ℝ) ^ k.degree v := by
    simp only [endSign, ← prod_pow]
    rw [prod_comm]
    refine prod_congr rfl fun v _ => ?_
    rw [Current.degree, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [← hs, Current.weight, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rw [mul_pow, mul_div_right_comm]

/-- `∑_{u = ±1} u^n = 2` if `n` is even, and `0` otherwise. -/
private theorem sum_sign_pow (n : ℕ) : ∑ u : ℤˣ, ((u : ℤ) : ℝ) ^ n = if Even n then 2 else 0 := by
  rw [sum_sign]
  split_ifs with h
  · simp [h.neg_one_pow]
    norm_num
  · simp [(Nat.not_even_iff_odd.1 h).neg_one_pow]

private theorem sum_signs_prod_pow (n : X → ℕ) :
    ∑ s : X → ℤˣ, ∏ v, ((s v : ℤ) : ℝ) ^ n v = if ∀ v, Even (n v) then 2 ^ Fintype.card X else 0 := by
  rw [← Fintype.prod_sum fun v (u : ℤˣ) => ((u : ℤ) : ℝ) ^ n v]
  simp only [sum_sign_pow]
  split_ifs with h
  · simp only [h, ite_true, prod_const, card_univ]
  · obtain ⟨v, hv⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

private theorem sources_eq_iff {ι : Type*} [Fintype ι] (x : ι → X) (k : Current X) :
    k.sources = oddSites x ↔ ∀ v, Even (k.degree v + #{i | x i = v}) := by
  simp only [Finset.ext_iff, Current.sources, oddSites, mem_filter, mem_univ, true_and, Nat.even_add']

/-- Absolute convergence of the sum of the weights. -/
private theorem summable_abs_weight (J : Matrix X X ℝ) : Summable fun k : Current X => |k.weight J| :=
  (hasSum_exp_sum fun e : Bond X => bondCoupling J e).2.summable

private theorem hasSum_currents {J : Matrix X X ℝ} (hJ : J.IsSymm) {ι : Type*} [Fintype ι] (x : ι → X) :
    HasSum (fun k : Current X => Real.exp ((∑ v, J v v) / 2) * 2 ^ Fintype.card X * if k.sources = oddSites x then k.weight J else 0)
      (∑ s : X → ℤˣ, signWeight 1 J 0 s * ∏ i, signField 1 s (x i)) := by
  have hprod (s : X → ℤˣ) : ∏ i, signField 1 s (x i) = ∏ v, ((s v : ℤ) : ℝ) ^ #{i | x i = v} := by
    simp only [signField_one_apply]
    rw [← prod_fiberwise' univ x fun v => ((s v : ℤ) : ℝ)]
    exact prod_congr rfl fun v _ => prod_const _
  have hone (s : X → ℤˣ) := (((hasSum_exp_sum fun e : Bond X => bondCoupling J e * endSign s e.1).1.mul_left
    (Real.exp ((∑ v, J v v) / 2))).mul_right (∏ i, signField 1 s (x i)))
  have hall := hasSum_sum fun s (_ : s ∈ (univ : Finset (X → ℤˣ))) => hone s
  simp only [← Real.exp_add, ← ferroExponent_signs hJ] at hall
  refine Eq.subst (motive := fun f => HasSum f _) (funext fun k => ?_) hall
  simp only [prod_bond_term, hprod, mul_assoc, ← prod_mul_distrib, ← pow_add]
  rw [← mul_sum, ← mul_sum, sum_signs_prod_pow]
  simp only [sources_eq_iff]
  split_ifs <;> ring

/-- Moments of signs as sums over currents (e.ferro.current, line 774). -/
theorem currentExpansion : Phi44Eps.CurrentExpansion.Stmt := by
  intro X _ _ J hJ
  refine ⟨summable_abs_weight J, fun ι _ x => ?_⟩
  rw [partition_mul_ferroExpect_top, ← tsum_mul_left]
  exact (hasSum_currents hJ x).tsum_eq.symm

end Phi44Eps.Proofs
