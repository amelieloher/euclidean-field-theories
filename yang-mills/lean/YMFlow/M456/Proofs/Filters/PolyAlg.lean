module

public import YMFlow.Paper.Defs.S13
import Mathlib.Algebra.Polynomial.Inductions

/-!
# x.filters: the algebra of the filters `χ_j`, `ψ_j`

Coefficient majorants (`|p_n| ≤ P_n`), the degrees, `χ_j(0) = 1`, `X ψ_j = 1 - χ_j` and the bound
`Σ |coeff| ≤ C^j` for `chiPoly`, `psiPoly` (13:164-167).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace YMFlow.M456.Proofs.Filters

/-- `P` majorises `p` coefficientwise. -/
def Maj (p P : ℝ[X]) : Prop := ∀ n, |p.coeff n| ≤ P.coeff n

/-- `P` has nonnegative coefficients. -/
def NonnegC (P : ℝ[X]) : Prop := ∀ n, 0 ≤ P.coeff n

theorem Maj.nonneg {p P : ℝ[X]} (h : Maj p P) : NonnegC P := fun n => (abs_nonneg _).trans (h n)

theorem maj_add {p q P Q : ℝ[X]} (hp : Maj p P) (hq : Maj q Q) : Maj (p + q) (P + Q) := fun n => by
  rw [coeff_add, coeff_add]; exact (abs_add_le _ _).trans (add_le_add (hp n) (hq n))

theorem maj_sub {p q P Q : ℝ[X]} (hp : Maj p P) (hq : Maj q Q) : Maj (p - q) (P + Q) := fun n => by
  rw [coeff_sub, coeff_add]; exact (abs_sub _ _).trans (add_le_add (hp n) (hq n))

theorem maj_one : Maj 1 1 := fun n => by
  rw [coeff_one]; split_ifs <;> simp

theorem maj_X : Maj X X := fun n => by
  rw [coeff_X]; split_ifs <;> simp

theorem maj_C_mul {p P : ℝ[X]} (a : ℝ) (hp : Maj p P) : Maj (C a * p) (C |a| * P) := fun n => by
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hp n) (abs_nonneg a)

theorem maj_mul {p q P Q : ℝ[X]} (hp : Maj p P) (hq : Maj q Q) : Maj (p * q) (P * Q) := fun n => by
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hp _) (hq _) (abs_nonneg _) (hp.nonneg _)

theorem maj_pow {p P : ℝ[X]} (hp : Maj p P) (k : ℕ) : Maj (p ^ k) (P ^ k) := by
  induction k with
  | zero => simpa using maj_one
  | succ k ih => rw [pow_succ, pow_succ]; exact maj_mul ih hp

theorem maj_sum {ι : Type} (s : Finset ι) (p P : ι → ℝ[X]) (h : ∀ i ∈ s, Maj (p i) (P i)) :
    Maj (∑ i ∈ s, p i) (∑ i ∈ s, P i) := fun n => by
  rw [finsetSum_coeff, finsetSum_coeff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i hi n)

theorem maj_mono {p P P' : ℝ[X]} (hp : Maj p P) (h : NonnegC (P' - P)) : Maj p P' := fun n => by
  have := h n; rw [coeff_sub] at this; linarith [hp n]

theorem maj_divX {p P : ℝ[X]} (hp : Maj p P) : Maj p.divX P.divX := fun n => by
  rw [coeff_divX, coeff_divX]; exact hp _

theorem nonnegC_add {P Q : ℝ[X]} (hP : NonnegC P) (hQ : NonnegC Q) : NonnegC (P + Q) := fun n => by
  rw [coeff_add]; exact add_nonneg (hP n) (hQ n)

theorem nonnegC_mul {P Q : ℝ[X]} (hP : NonnegC P) (hQ : NonnegC Q) : NonnegC (P * Q) := fun n => by
  rw [coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hP _) (hQ _)

theorem nonnegC_C {a : ℝ} (ha : 0 ≤ a) : NonnegC (C a) := fun n => by
  rw [coeff_C]; split_ifs <;> simp [ha]

theorem nonnegC_pow {P : ℝ[X]} (hP : NonnegC P) (k : ℕ) : NonnegC (P ^ k) := by
  induction k with
  | zero => simpa using nonnegC_C zero_le_one
  | succ k ih => rw [pow_succ]; exact nonnegC_mul ih hP

/-- The sum of the absolute coefficients is at most the value at `1` of a majorant. -/
theorem l1_le_eval_one {p P : ℝ[X]} (hp : Maj p P) :
    ∑ i ∈ p.support, |p.coeff i| ≤ P.eval 1 := by
  rw [eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  refine (Finset.sum_le_sum fun i _ => hp i).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro i hi
    rw [mem_support_iff] at hi ⊢
    have h1 := hp i
    have h2 : 0 < |p.coeff i| := abs_pos.mpr hi
    exact (lt_of_lt_of_le h2 h1).ne'
  · intro i _ _; exact hp.nonneg i

theorem eval_one_divX_le {P : ℝ[X]} (hP : NonnegC P) : P.divX.eval 1 ≤ P.eval 1 := by
  conv_rhs => rw [← divX_mul_X_add P]
  simp only [eval_add, eval_mul, eval_X, eval_C, mul_one]
  linarith [hP 0]

/-! ## Chebyshev polynomials composed with `1 - aX` -/

/-- `T_n(q)` is majorised by `(1 + 2Q)^n` if `q` is majorised by `Q`. -/
theorem maj_T_comp {q Q : ℝ[X]} (hq : Maj q Q) (n : ℕ) :
    Maj ((Chebyshev.T ℝ n).comp q) ((1 + C 2 * Q) ^ n) := by
  have hQ := hq.nonneg
  have hR : NonnegC (1 + C 2 * Q) :=
    nonnegC_add (by simpa using nonnegC_C zero_le_one)
      (nonnegC_mul (nonnegC_C (by norm_num : (0:ℝ) ≤ 2)) hQ)
  suffices ∀ n : ℕ, Maj ((Chebyshev.T ℝ n).comp q) ((1 + C 2 * Q) ^ n) ∧
      Maj ((Chebyshev.T ℝ (n + 1 : ℕ)).comp q) ((1 + C 2 * Q) ^ (n + 1)) from (this n).1
  intro n
  induction n with
  | zero =>
    refine ⟨by simpa using maj_one, ?_⟩
    simp only [zero_add, Nat.cast_one, Chebyshev.T_one, X_comp, pow_one]
    refine maj_mono hq ?_
    have : 1 + C 2 * Q - Q = C 1 + Q := by rw [C_1, C_ofNat]; ring1
    rw [this]; exact nonnegC_add (nonnegC_C zero_le_one) hQ
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hT : (Chebyshev.T ℝ ((k + 1 + 1 : ℕ) : ℤ)).comp q =
        C 2 * (q * (Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).comp q) - (Chebyshev.T ℝ (k : ℤ)).comp q := by
      have := Chebyshev.T_add_two ℝ (k : ℤ)
      push_cast
      rw [show (k : ℤ) + 1 + 1 = k + 2 by ring, this]
      simp only [sub_comp, mul_comp, X_comp]
      rw [← C_ofNat, C_comp]; ring1
    rw [hT]
    have h1 := maj_sub (maj_C_mul 2 (maj_mul hq ih.2)) ih.1
    refine maj_mono h1 ?_
    have : (1 + C 2 * Q) ^ (k + 1 + 1) - (C |(2:ℝ)| * (Q * (1 + C 2 * Q) ^ (k + 1)) + (1 + C 2 * Q) ^ k) =
        (1 + C 2 * Q) ^ k * (C 2 * Q) := by
      rw [abs_two, C_ofNat]; ring1
    rw [this]
    exact nonnegC_mul (nonnegC_pow hR k) (nonnegC_mul (nonnegC_C (by norm_num)) hQ)

/-! ## The inner polynomial of `χ_j` -/

/-- The polynomial whose cube is `χ_j` (the square of the quotient of (e.filter)). -/
def innerP (lamStar : ℝ) (j : ℕ) : ℝ[X] :=
  C ((j : ℝ) ^ 2)⁻¹ * (C (j : ℝ) + ∑ n ∈ Finset.Icc 1 (j - 1),
    C (2 * ((j : ℝ) - n)) * (Chebyshev.T ℝ n).comp (1 - C (2 / lamStar) * X))

theorem chiPoly_eq (lamStar : ℝ) (j : ℕ) : chiPoly lamStar j = innerP lamStar j ^ 3 := rfl

theorem sum_Icc_sub (j : ℕ) : ∑ n ∈ Finset.Icc 1 (j - 1), (2 * ((j : ℝ) - n)) = (j : ℝ) ^ 2 - j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hIcc : Finset.Icc 1 (k + 1 - 1) = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega)]
    have : ∑ n ∈ Finset.Icc 1 (k - 1), 2 * (((k + 1 : ℕ) : ℝ) - n) =
        ∑ n ∈ Finset.Icc 1 (k - 1), 2 * ((k : ℝ) - n) + ∑ _n ∈ Finset.Icc 1 (k - 1), (2 : ℝ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring1
    rw [this, ih, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hk1 : ((k + 1 - 1 - 1 : ℕ) : ℝ) = k - 1 := by
      rw [show k + 1 - 1 - 1 = k - 1 by omega, Nat.cast_sub (by omega)]; simp
    rw [show k - 1 + 1 - 1 = k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast; ring1

theorem innerP_eval_zero (lamStar : ℝ) {j : ℕ} (hj : 1 ≤ j) : (innerP lamStar j).eval 0 = 1 := by
  simp only [innerP, eval_mul, eval_C, eval_add, eval_finsetSum, eval_comp, eval_sub, eval_one,
    eval_X, mul_zero, sub_zero, Chebyshev.T_eval_one, mul_one]
  rw [sum_Icc_sub]
  have : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  field_simp; ring1

theorem chiPoly_eval_zero (lamStar : ℝ) {j : ℕ} (hj : 1 ≤ j) : (chiPoly lamStar j).eval 0 = 1 := by
  rw [chiPoly_eq, eval_pow, innerP_eval_zero lamStar hj, one_pow]

theorem X_mul_psiPoly (lamStar : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    X * psiPoly lamStar j = 1 - chiPoly lamStar j := by
  have h := divX_mul_X_add (1 - chiPoly lamStar j)
  have h0 : (1 - chiPoly lamStar j).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, chiPoly_eval_zero lamStar hj, sub_self]
  rw [h0, C_0, add_zero] at h
  rw [psiPoly, mul_comm, h]

theorem innerP_natDegree (lamStar : ℝ) (j : ℕ) : (innerP lamStar j).natDegree ≤ j := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le ?_ ?_)
  · exact (natDegree_C _).le.trans (Nat.zero_le _)
  · refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [Chebyshev.natDegree_T]
    have h1 : (1 - C (2 / lamStar) * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    have := Finset.mem_Icc.mp hn
    calc ((n : ℤ).natAbs) * (1 - C (2 / lamStar) * X).natDegree ≤ n * 1 := by
          simp only [Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ h1
      _ ≤ j := by omega

theorem chiPoly_natDegree (lamStar : ℝ) (j : ℕ) : (chiPoly lamStar j).natDegree ≤ 3 * j := by
  rw [chiPoly_eq]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (innerP_natDegree lamStar j))

theorem psiPoly_natDegree (lamStar : ℝ) (j : ℕ) : (psiPoly lamStar j).natDegree ≤ 3 * j := by
  rw [psiPoly]
  refine natDegree_divX_le.trans ((natDegree_sub_le _ _).trans (max_le (by simp) ?_))
  exact chiPoly_natDegree lamStar j

/-! ## The sums of the absolute coefficients -/

/-- The majorant of the inner polynomial. -/
def innerM (lamStar : ℝ) (j : ℕ) : ℝ[X] :=
  C ((j : ℝ) ^ 2)⁻¹ * (C (j : ℝ) + ∑ n ∈ Finset.Icc 1 (j - 1),
    C (2 * ((j : ℝ) - n)) * (1 + C 2 * (1 + C |2 / lamStar| * X)) ^ n)

theorem maj_innerP (lamStar : ℝ) (j : ℕ) : Maj (innerP lamStar j) (innerM lamStar j) := by
  have hj2 : |((j : ℝ) ^ 2)⁻¹| = ((j : ℝ) ^ 2)⁻¹ := abs_of_nonneg (by positivity)
  have hq : Maj (1 - C (2 / lamStar) * X) (1 + C |2 / lamStar| * X) := maj_sub maj_one (maj_C_mul _ maj_X)
  have := maj_C_mul ((j : ℝ) ^ 2)⁻¹ (maj_add (maj_C_mul (j : ℝ) maj_one)
    (maj_sum (Finset.Icc 1 (j - 1)) _ _ fun n _ => maj_C_mul (2 * ((j : ℝ) - n)) (maj_T_comp hq n)))
  rw [hj2, abs_of_nonneg (Nat.cast_nonneg (j : ℕ))] at this
  simp only [mul_one] at this
  rw [innerP, innerM]
  have hs : ∑ n ∈ Finset.Icc 1 (j - 1), C |2 * ((j : ℝ) - n)| * (1 + C 2 * (1 + C |2 / lamStar| * X)) ^ n =
      ∑ n ∈ Finset.Icc 1 (j - 1), C (2 * ((j : ℝ) - n)) * (1 + C 2 * (1 + C |2 / lamStar| * X)) ^ n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have := Finset.mem_Icc.mp hn
    have h : (n : ℝ) ≤ j := by exact_mod_cast (by omega : n ≤ j)
    rw [abs_of_nonneg (show 0 ≤ 2 * ((j : ℝ) - n) by linarith)]
  rw [hs] at this
  exact this

theorem innerM_eval_one_le {lamStar : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    (innerM lamStar j).eval 1 ≤ 3 * (3 + 2 * |2 / lamStar|) ^ j := by
  set A := 3 + 2 * |2 / lamStar| with hA
  have hA1 : 1 ≤ A := by rw [hA]; linarith [abs_nonneg (2 / lamStar)]
  simp only [innerM, eval_mul, eval_C, eval_add, eval_finsetSum, eval_pow, eval_one, eval_X, mul_one]
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsum : ∑ n ∈ Finset.Icc 1 (j - 1), 2 * ((j : ℝ) - n) * (1 + 2 * (1 + |2 / lamStar|)) ^ n ≤
      ∑ n ∈ Finset.Icc 1 (j - 1), 2 * ((j : ℝ) - n) * A ^ j := by
    refine Finset.sum_le_sum fun n hn => ?_
    have := Finset.mem_Icc.mp hn
    have h : (n : ℝ) ≤ j := by exact_mod_cast (by omega : n ≤ j)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [show 1 + 2 * (1 + |2 / lamStar|) = A by rw [hA]; ring1]
    exact pow_le_pow_right₀ hA1 (by omega)
  rw [← Finset.sum_mul, sum_Icc_sub] at hsum
  have hAj : 1 ≤ A ^ j := one_le_pow₀ hA1
  have hj2 : 0 < (j : ℝ) ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hj2]
  nlinarith

/-- `Σ |χ_j coeff| ≤ (27 A³)^j` and `Σ |ψ_j coeff| ≤ (28 A³)^j`, `A = 3 + 2|2/λ_*|`. -/
theorem chiPoly_l1 (lamStar : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ i ∈ (chiPoly lamStar j).support, |(chiPoly lamStar j).coeff i| ≤
      (28 * (3 + 2 * |2 / lamStar|) ^ 3) ^ j ∧
    ∑ i ∈ (psiPoly lamStar j).support, |(psiPoly lamStar j).coeff i| ≤
      (28 * (3 + 2 * |2 / lamStar|) ^ 3) ^ j := by
  have hA1 : 1 ≤ 3 + 2 * |2 / lamStar| := by linarith [abs_nonneg (2 / lamStar)]
  have hle1 := innerM_eval_one_le (lamStar := lamStar) hj
  generalize 3 + 2 * |2 / lamStar| = A at hA1 hle1 ⊢
  have hm := maj_pow (maj_innerP lamStar j) 3
  have hm0 : 0 ≤ (innerM lamStar j).eval 1 := by
    rw [eval_eq_sum, Polynomial.sum_def]
    exact Finset.sum_nonneg fun i _ => by simpa using (maj_innerP lamStar j).nonneg i
  have h3 : (innerM lamStar j ^ 3).eval 1 ≤ 27 * (A ^ 3) ^ j := by
    rw [eval_pow]
    calc (innerM lamStar j).eval 1 ^ 3 ≤ (3 * A ^ j) ^ 3 := pow_le_pow_left₀ hm0 hle1 3
      _ = 27 * (A ^ 3) ^ j := by ring1
  have hAj : 1 ≤ (A ^ 3) ^ j := one_le_pow₀ (one_le_pow₀ hA1)
  have hle : 28 * (A ^ 3) ^ j ≤ (28 * A ^ 3) ^ j := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  constructor
  · rw [chiPoly_eq]; linarith [l1_le_eval_one hm]
  · have hp : Maj (psiPoly lamStar j) (1 + innerM lamStar j ^ 3).divX := by
      rw [psiPoly, chiPoly_eq]; exact maj_divX (maj_sub maj_one hm)
    have hn : NonnegC (1 + innerM lamStar j ^ 3) := (maj_sub maj_one hm).nonneg
    have := (l1_le_eval_one hp).trans (eval_one_divX_le hn)
    rw [eval_add, eval_one] at this
    linarith

end YMFlow.M456.Proofs.Filters
