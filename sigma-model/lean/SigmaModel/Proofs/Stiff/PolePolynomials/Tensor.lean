module

public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Poly
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomials given by a tensor of coefficients, for `PolePolynomials` (P2:L2712–2716)

`tensorPoly r U = ∑ I, U I * ∏ m, X (I m)`. A partial derivative inserts the variable of the
derivative in every slot, and the substitution of zero for the parameters keeps the tuples of
coordinates. A bound of `U` by a product of weights is kept by derivatives, and it sums to a bound
of the coefficient sum which does not depend on the number of variables.
-/

public section

open Finset MvPolynomial SigmaModel.Stiff SigmaModel.GaussianFreeEnergy

namespace SigmaModel.PolePolynomials

variable {σ κ E : Type}

/-- The polynomial with the coefficient tensor `U`. -/
@[expose] noncomputable def tensorPoly [Fintype σ] [DecidableEq σ] (r : ℕ)
    (U : (Fin r → σ) → ℝ) : MvPolynomial σ ℝ :=
  ∑ I, C (U I) * ∏ m, X (I m)

theorem eval_tensorPoly [Fintype σ] [DecidableEq σ] (r : ℕ) (U : (Fin r → σ) → ℝ)
    (x : σ → ℝ) : eval x (tensorPoly r U) = ∑ I, U I * ∏ m, x (I m) := by
  simp only [tensorPoly, map_sum, map_mul, eval_C, map_prod, eval_X]

theorem totalDegree_tensorPoly_le [Fintype σ] [DecidableEq σ] (r : ℕ)
    (U : (Fin r → σ) → ℝ) : (tensorPoly r U).totalDegree ≤ r := by
  refine totalDegree_finsetSum_le fun I _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp [totalDegree_X]

private theorem pderiv_prod_X (i : σ) (r : ℕ) (I : Fin (r + 1) → σ) :
    pderiv i (∏ m, (X (I m) : MvPolynomial σ ℝ)) =
      ∑ k, pderiv i (X (I k)) * ∏ m, X (I (k.succAbove m)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := ih (fun m => I m.succ)
    rw [Fin.prod_univ_succ, pderiv_mul, h, Fin.sum_univ_succ (n := r + 1), mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_succ (fun m => (X (I (k.succ.succAbove m)) : MvPolynomial σ ℝ))]
    simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
    ring

theorem pderiv_tensorPoly [Fintype σ] [DecidableEq σ] (i : σ) (r : ℕ)
    (U : (Fin (r + 1) → σ) → ℝ) :
    pderiv i (tensorPoly (r + 1) U) =
      tensorPoly r (fun I => ∑ k : Fin (r + 1), U (Fin.insertNth k i I)) := by
  have hk (k : Fin (r + 1)) :
      ∑ I : Fin (r + 1) → σ, C (U I) * (pderiv i (X (I k)) * ∏ m, X (I (k.succAbove m))) =
        ∑ J : Fin r → σ, C (U (Fin.insertNth k i J)) * ∏ m, (X (J m) : MvPolynomial σ ℝ) := by
    have he (a : σ) (J : Fin r → σ) :
        (Fin.insertNthEquiv (fun _ => σ) k) (a, J) = Fin.insertNth (α := fun _ => σ) k a J :=
      rfl
    rw [← (Fin.insertNthEquiv (fun _ => σ) k).sum_comp, Fintype.sum_prod_type]
    simp only [he, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [sum_eq_single i]
    · simp
    · intro a _ ha
      simp [pderiv_X_of_ne ha]
    · simp
  have h (I : Fin (r + 1) → σ) : pderiv i (C (U I) * ∏ m, X (I m)) =
      ∑ k, C (U I) * (pderiv i (X (I k)) * ∏ m, X (I (k.succAbove m))) := by
    rw [pderiv_C_mul, pderiv_prod_X, mul_sum]
  simp only [tensorPoly, map_sum, h]
  rw [sum_comm]
  simp only [hk]
  rw [sum_comm]
  exact sum_congr rfl fun J _ => (sum_mul _ _ _).symm

theorem pderiv_tensorPoly_zero [Fintype σ] [DecidableEq σ] (i : σ) (U : (Fin 0 → σ) → ℝ) :
    pderiv i (tensorPoly 0 U) = 0 := by
  simp [tensorPoly]

theorem dl_append (l l' : List σ) (P : MvPolynomial σ ℝ) : dl (l ++ l') P = dl l (dl l' P) :=
  List.foldr_append

theorem dl_zero (l : List σ) : dl l (0 : MvPolynomial σ ℝ) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [dl_cons, ih, map_zero]

/-- More derivatives than the degree give zero. -/
theorem dl_tensorPoly_of_lt [Fintype σ] [DecidableEq σ] {l : List σ} {r : ℕ}
    (U : (Fin r → σ) → ℝ) (h : r < l.length) : dl l (tensorPoly r U) = 0 := by
  induction r generalizing l with
  | zero =>
    obtain ⟨l', i, rfl⟩ := (List.eq_nil_or_concat l).resolve_left (by rintro rfl; simp at h)
    rw [List.concat_eq_append, dl_append, dl_cons, dl_nil, pderiv_tensorPoly_zero, dl_zero]
  | succ r ih =>
    obtain ⟨l', i, rfl⟩ := (List.eq_nil_or_concat l).resolve_left (by rintro rfl; simp at h)
    rw [List.concat_eq_append, dl_append, dl_cons, dl_nil, pderiv_tensorPoly]
    exact ih _ (by simpa using h)

/-- A product bound of the coefficients is kept by derivatives. -/
theorem exists_dl_tensorPoly [Fintype σ] [DecidableEq σ] (w : σ → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hw1 : ∀ s, w s ≤ 1) (l : List σ) (r : ℕ) (U : (Fin (r + l.length) → σ) → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hU : ∀ I, |U I| ≤ K * ∏ m, w (I m)) :
    ∃ V : (Fin r → σ) → ℝ, dl l (tensorPoly (r + l.length) U) = tensorPoly r V ∧
      ∀ I, |V I| ≤ ((r + l.length : ℕ) : ℝ) ^ l.length * K * ∏ m, w (I m) := by
  induction l using List.reverseRecOn generalizing K with
  | nil => exact ⟨U, rfl, by simpa using hU⟩
  | append_singleton l i ih =>
    have hlen : r + (l ++ [i]).length = (r + l.length) + 1 := by simp; omega
    revert U
    rw [hlen]
    intro U hU
    set U' : (Fin (r + l.length) → σ) → ℝ :=
      fun I => ∑ k : Fin (r + l.length + 1), U (Fin.insertNth k i I) with hU'
    have hb (I : Fin (r + l.length) → σ) :
        |U' I| ≤ (((r + l.length + 1 : ℕ) : ℝ) * K) * ∏ m, w (I m) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h1 (k : Fin (r + l.length + 1)) :
          |U (Fin.insertNth k i I)| ≤ K * ∏ m, w (I m) := by
        refine (hU _).trans (mul_le_mul_of_nonneg_left ?_ hK)
        rw [Fin.prod_univ_succAbove
          (fun m => w (Fin.insertNth (α := fun _ => σ) k i I m)) k]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        exact mul_le_of_le_one_left (prod_nonneg fun _ _ => hw0 _) (hw1 _)
      refine (sum_le_sum fun k _ => h1 k).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    obtain ⟨V, hV, hVb⟩ := ih U' _ (mul_nonneg (Nat.cast_nonneg _) hK) hb
    refine ⟨V, ?_, fun I => (hVb I).trans ?_⟩
    · rw [dl_append, dl_cons, dl_nil, pderiv_tensorPoly]
      exact hV
    · refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => hw0 _)
      rw [List.length_append, List.length_singleton, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
        (mul_nonneg (Nat.cast_nonneg _) hK)
      exact_mod_cast (by omega : r + l.length ≤ r + l.length + 1)

theorem sub0_tensorPoly [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E] (r : ℕ)
    (U : (Fin r → κ ⊕ E) → ℝ) :
    sub0 (tensorPoly r U) = tensorPoly r (fun c => U (fun m => Sum.inr (c m))) := by
  have he : Function.Injective fun (c : Fin r → E) (m : Fin r) => (Sum.inr (c m) : κ ⊕ E) :=
    fun a b h => funext fun m => Sum.inr_injective (congrFun h m)
  have hC (a : ℝ) : sub0 (κ := κ) (E := E) (C a) = C a := by simp [sub0]
  unfold tensorPoly
  rw [map_sum]
  simp only [map_mul, map_prod, hC]
  symm
  refine Fintype.sum_of_injective _ he _ _ (fun I hI => ?_) fun c => ?_
  · have h : ∃ m, ∃ k, I m = Sum.inl k := by
      by_contra hcon
      refine hI ?_
      have h (m : Fin r) : ∃ e, I m = Sum.inr e := by
        rcases hIm : I m with k | e
        · exact absurd ⟨m, k, hIm⟩ hcon
        · exact ⟨e, rfl⟩
      choose c hc using h
      exact ⟨c, funext fun m => (hc m).symm⟩
    obtain ⟨m, k, hk⟩ := h
    rw [prod_eq_zero (mem_univ m) (by rw [hk, sub0_X_inl]), mul_zero]
  · simp only [sub0_X_inr]

theorem csum_X [DecidableEq σ] (s : σ) : coefficientSum (X s : MvPolynomial σ ℝ) = 1 := by
  rw [X, csum_monomial, abs_one]

theorem csum_prod_X_le [DecidableEq σ] {α : Type*} (s : Finset α) (f : α → σ) :
    coefficientSum (∏ a ∈ s, (X (f a) : MvPolynomial σ ℝ)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, ← C_1, C_apply, csum_monomial, abs_one]
  | insert a s ha ih =>
    rw [prod_insert ha]
    refine (csum_mul_le _ _).trans ?_
    rw [csum_X, one_mul]
    exact ih

theorem csum_C_mul_le (a : ℝ) (P : MvPolynomial σ ℝ) :
    coefficientSum (C a * P) ≤ |a| * coefficientSum P := by
  rw [C_apply]
  exact csum_monomial_mul_le _ _ _

theorem csum_tensorPoly_le [Fintype σ] [DecidableEq σ] (r : ℕ) (U : (Fin r → σ) → ℝ) :
    coefficientSum (tensorPoly r U) ≤ ∑ I, |U I| := by
  refine (csum_sum_le _ _).trans (sum_le_sum fun I _ => (csum_C_mul_le _ _).trans ?_)
  exact mul_le_of_le_one_right (abs_nonneg _) (csum_prod_X_le _ _)

theorem csum_neg (P : MvPolynomial σ ℝ) : coefficientSum (-P) = coefficientSum P := by
  unfold coefficientSum
  rw [support_neg]
  refine sum_congr rfl fun m _ => ?_
  change |-(P.coeff m)| = _
  exact abs_neg _

theorem csum_sub_le (P Q : MvPolynomial σ ℝ) :
    coefficientSum (P - Q) ≤ coefficientSum P + coefficientSum Q := by
  rw [sub_eq_add_neg]
  exact (csum_add_le _ _).trans_eq (by rw [csum_neg])

theorem dl_sub (l : List σ) (P Q : MvPolynomial σ ℝ) : dl l (P - Q) = dl l P - dl l Q := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [dl_cons, ih, map_sub]

/-- A bound by exponentials of at most six distances gives a bound by the product of
exponentials with a sixth of the rate. -/
private theorem le_prod_exp {r : ℕ} (hr : r ≤ 6) {x K rate : ℝ} (hrate : 0 ≤ rate)
    (hK : 0 ≤ K) (n : Fin r → ℕ) (h0 : x ≤ K) (h : ∀ m, x ≤ K * Real.exp (-rate * n m)) :
    x ≤ K * ∏ m, Real.exp (-(rate / 6) * n m) := by
  rcases isEmpty_or_nonempty (Fin r) with he | he
  · simpa using h0
  obtain ⟨M, -, hM⟩ := (univ : Finset (Fin r)).exists_max_image n univ_nonempty
  refine (h M).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum]
  have hs : (∑ m, (n m : ℝ)) ≤ 6 * n M := by
    refine (sum_le_sum fun m _ => (Nat.cast_le (α := ℝ)).2 (hM m (mem_univ _))).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left hs hrate
  linarith

/-- The coefficient sum of a mixed derivative at parameter zero of a tensor polynomial with
exponential decay between all pairs of its labels. The bound depends on the number of coordinates
only through the exponential sum `S`. -/
theorem csum_dl_tensorPoly_le {Λ : Type*} [Fintype κ] [DecidableEq κ] [Fintype E]
    [DecidableEq E] (lab : κ ⊕ E → Λ) (dist : Λ → Λ → ℕ) {j : ℕ} (hj : j ≤ 6)
    (T : (Fin j → κ ⊕ E) → ℝ) {K rate S : ℝ} (hK : 0 ≤ K) (hrate : 0 ≤ rate) (hS : 1 ≤ S)
    (hsum : ∀ y, ∑ e : E, Real.exp (-(rate / 6) * dist y (lab (Sum.inr e))) ≤ S)
    (hT : ∀ I a b, |T I| ≤ K * Real.exp (-rate * dist (lab (I a)) (lab (I b))))
    {l : List (κ ⊕ E)} (hl : l ≠ []) :
    coefficientSum (sub0 (dl l (tensorPoly j T))) ≤ (6 : ℝ) ^ 6 * K * S ^ 6 := by
  have hbound : 0 ≤ (6 : ℝ) ^ 6 * K * S ^ 6 := by
    have : 0 ≤ S := zero_le_one.trans hS
    positivity
  rcases lt_or_ge j l.length with h | h
  · rw [dl_tensorPoly_of_lt T h, map_zero]
    simpa [coefficientSum] using hbound
  obtain ⟨l', i, rfl⟩ := (List.eq_nil_or_concat l).resolve_left hl
  rw [List.concat_eq_append] at h ⊢
  rw [List.length_append, List.length_singleton] at h
  obtain ⟨r, rfl⟩ : ∃ r, j = r + l'.length + 1 := ⟨j - l'.length - 1, by omega⟩
  set w : κ ⊕ E → ℝ := fun s => Real.exp (-(rate / 6) * dist (lab i) (lab s)) with hw
  have hw0 (s) : 0 ≤ w s := (Real.exp_pos _).le
  have hw1 (s) : w s ≤ 1 := by
    refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _))
    linarith
  set U : (Fin (r + l'.length) → κ ⊕ E) → ℝ :=
    fun I => ∑ k : Fin (r + l'.length + 1), T (Fin.insertNth k i I) with hU
  have hUb (I : Fin (r + l'.length) → κ ⊕ E) :
      |U I| ≤ (((r + l'.length + 1 : ℕ) : ℝ) * K) * ∏ m, w (I m) := by
    have h1 (k : Fin (r + l'.length + 1)) : |T (Fin.insertNth k i I)| ≤ K * ∏ m, w (I m) := by
      refine le_prod_exp (by omega) hrate hK (fun m => dist (lab i) (lab (I m))) ?_ fun m => ?_
      · refine (hT _ k k).trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 ?_))
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      · have := hT (Fin.insertNth k i I) k (k.succAbove m)
        rwa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at this
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => h1 k).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  obtain ⟨V, hV, hVb⟩ := exists_dl_tensorPoly w hw0 hw1 l' r U _
    (mul_nonneg (Nat.cast_nonneg _) hK) hUb
  rw [dl_append, dl_cons, dl_nil, pderiv_tensorPoly, ← hU, hV, sub0_tensorPoly]
  refine (csum_tensorPoly_le _ _).trans ?_
  set A : ℝ := ((r + l'.length : ℕ) : ℝ) ^ l'.length * (((r + l'.length + 1 : ℕ) : ℝ) * K)
    with hA
  have hA0 : 0 ≤ A := by positivity
  have hsw : ∑ c : Fin r → E, ∏ m, w (Sum.inr (c m)) = (∑ e : E, w (Sum.inr e)) ^ r :=
    (Fintype.sum_pow (fun e => w (Sum.inr e)) r).symm
  refine (sum_le_sum fun c _ => hVb _).trans ?_
  rw [← mul_sum, hsw]
  have h6 : A ≤ (6 : ℝ) ^ 6 * K := by
    have h1 : ((r + l'.length : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : r + l'.length ≤ 6)
    have h2 : ((r + l'.length + 1 : ℕ) : ℝ) ≤ 6 := by
      exact_mod_cast (by omega : r + l'.length + 1 ≤ 6)
    have h3 : ((r + l'.length : ℕ) : ℝ) ^ l'.length ≤ (6 : ℝ) ^ 5 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    refine (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 hK)
      (mul_nonneg (Nat.cast_nonneg _) hK) (by positivity)).trans_eq (by ring)
  have h7 : (∑ e : E, w (Sum.inr e)) ^ r ≤ S ^ 6 :=
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => hw0 _) (hsum _) _).trans
      (pow_le_pow_right₀ hS (by omega))
  exact mul_le_mul h6 h7 (pow_nonneg (sum_nonneg fun _ _ => hw0 _) _) (by positivity)

end SigmaModel.PolePolynomials
