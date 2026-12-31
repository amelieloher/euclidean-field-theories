module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exponentials of bounded generators of contractions

For a contraction `C` of a real Banach space and `s ≥ 0` the operator `exp (s (C − 1))` is a contraction. Two estimates compare such exponentials with each other and with the powers of `C`. They are the
elementary part of the Hille–Yosida theorem, used for the semigroup of paper, line 5673.
-/

public section

open NormedSpace Set

namespace Phi44Eps.Proofs.Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

theorem exp_add_eq_mul {P Q : E →L[ℝ] E} (h : Commute P Q) : exp (P + Q) = exp P * exp Q := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  exact exp_add_of_commute h

private theorem exp_natCast_smul (n : ℕ) (P : E →L[ℝ] E) : exp ((n : ℝ) • P) = exp P ^ n := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  rw [Nat.cast_smul_eq_nsmul, exp_nsmul]

omit [CompleteSpace E] in
theorem apply_le_of_norm_le_one {C : E →L[ℝ] E} (hC : ‖C‖ ≤ 1) (x : E) : ‖C x‖ ≤ ‖x‖ :=
  (C.le_of_opNorm_le hC x).trans_eq (one_mul _)

omit [CompleteSpace E] in
private theorem norm_pow_le_one {C : E →L[ℝ] E} (hC : ‖C‖ ≤ 1) (n : ℕ) : ‖C ^ n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih => exact (pow_succ C n) ▸ (norm_mul_le _ _).trans ((mul_le_mul ih hC (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

omit [CompleteSpace E] in
private theorem norm_exp_smul_le {C : E →L[ℝ] E} (hC : ‖C‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) : ‖exp (s • C)‖ ≤ Real.exp s := by
  rw [exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ]
  refine tsum_of_norm_bounded (expSeries_div_hasSum_exp s) fun n => ?_
  rw [smul_pow, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ((n.factorial : ℝ)⁻¹ * s ^ n) * 1 := mul_le_mul_of_nonneg_left (norm_pow_le_one hC n) (by positivity)
    _ = _ := by ring

/-- `exp (s (C − 1))` is a contraction. -/
theorem norm_exp_sub_one_le {C : E →L[ℝ] E} (hC : ‖C‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) : ‖exp (s • (C - 1))‖ ≤ 1 := by
  have h : exp (s • (C - 1)) = Real.exp (-s) • exp (s • C) := by
    have e : s • (C - 1) = algebraMap ℝ (E →L[ℝ] E) (-s) + s • C := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul]
      abel
    rw [e, exp_add_eq_mul (Algebra.commute_algebraMap_left _ _), ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [h, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (-s) * Real.exp s := mul_le_mul_of_nonneg_left (norm_exp_smul_le hC hs) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem hasDerivAt_exp_apply (P : E →L[ℝ] E) (x : E) (s : ℝ) : HasDerivAt (fun u : ℝ => exp (u • P) x) (exp (s • P) (P x)) s :=
  ((ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const P s))

/-- Two contraction semigroups with commuting bounded generators. -/
theorem norm_exp_sub_exp_le {P Q : E →L[ℝ] E} (hPQ : Commute P Q) (hP : ∀ s : ℝ, 0 ≤ s → ‖exp (s • P)‖ ≤ 1) (hQ : ∀ s : ℝ, 0 ≤ s → ‖exp (s • Q)‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖exp (t • P) x - exp (t • Q) x‖ ≤ t * ‖P x - Q x‖ := by
  have e (s : ℝ) : exp (t • Q) * exp (s • (P - Q)) = exp (s • P) * exp ((t - s) • Q) := by
    rw [← exp_add_eq_mul, ← exp_add_eq_mul]
    · congr 1
      rw [smul_sub, sub_smul]
      abel
    · exact (hPQ.smul_left _).smul_right _
    · exact ((hPQ.symm.sub_right (Commute.refl Q)).smul_left _).smul_right _
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => exp (t • Q) (exp (u • (P - Q)) x)) (exp (t • Q) (exp (s • (P - Q)) ((P - Q) x))) s :=
    (exp (t • Q)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_apply (P - Q) x s)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (C := ‖P x - Q x‖) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => by
    rw [← mul_apply_eq_comp, e]
    exact (apply_le_of_norm_le_one (hP s hs.1) _).trans (apply_le_of_norm_le_one (hQ _ (sub_nonneg.2 hs.2.le)) _)) t (right_mem_Icc.2 ht)
  have h₁ : exp (t • Q) (exp (t • (P - Q)) x) = exp (t • P) x := by
    rw [← mul_apply_eq_comp, e, sub_self, zero_smul, exp_zero, mul_one]
  rw [h₁, zero_smul, exp_zero, sub_zero, mul_comm] at h
  exact h

theorem norm_exp_sub_self_le {P : E →L[ℝ] E} (hP : ∀ s : ℝ, 0 ≤ s → ‖exp (s • P)‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : E) : ‖exp (t • P) x - x‖ ≤ t * ‖P x‖ := by
  simpa using norm_exp_sub_exp_le (Commute.zero_right P) hP (fun s _ => by simpa using norm_one_le) ht x

/-- One step of the exponential formula. -/
private theorem norm_exp_sub_step_le {C : E →L[ℝ] E} (hC : ‖C‖ ≤ 1) (x : E) : ‖exp (C - 1) x - C x‖ ≤ ‖(C - 1) ((C - 1) x)‖ := by
  have hP (s : ℝ) (hs : 0 ≤ s) := norm_exp_sub_one_le hC hs
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => exp (u • (C - 1)) x - u • (C - 1) x) (exp (s • (C - 1)) ((C - 1) x) - (1 : ℝ) • (C - 1) x) s :=
    (hasDerivAt_exp_apply (C - 1) x s).sub ((hasDerivAt_id s).smul_const _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ‖(C - 1) ((C - 1) x)‖) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => by
    rw [one_smul]
    exact (norm_exp_sub_self_le hP hs.1 _).trans (mul_le_of_le_one_left (norm_nonneg _) hs.2.le))
  refine le_of_eq_of_le (congrArg norm ?_) h
  simp only [one_smul, zero_smul, exp_zero, sub_apply, one_apply_eq_self]
  abel

omit [CompleteSpace E] in
private theorem norm_pow_sub_pow_le {S C : E →L[ℝ] E} (h : Commute S C) (hS : ‖S‖ ≤ 1) (hC : ‖C‖ ≤ 1) (x : E) (n : ℕ) : ‖(S ^ n) x - (C ^ n) x‖ ≤ n * ‖S x - C x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (S ^ (n + 1)) x - (C ^ (n + 1)) x = (S ^ n) (S x - C x) + C ((S ^ n) x - (C ^ n) x) := by
      have h₁ : (S ^ n) (C x) = C ((S ^ n) x) := congrArg (fun L : E →L[ℝ] E => L x) (h.pow_left n).eq
      rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, map_sub, map_sub, h₁]
      abel
    rw [e]
    calc _ ≤ ‖S x - C x‖ + ‖(S ^ n) x - (C ^ n) x‖ := (norm_add_le _ _).trans (add_le_add (apply_le_of_norm_le_one (norm_pow_le_one hS n) _) (apply_le_of_norm_le_one hC _))
      _ ≤ ‖S x - C x‖ + n * ‖S x - C x‖ := by gcongr
      _ = _ := by push_cast; ring

/-- The exponential formula with its error: `exp (n (C − 1))` and `Cⁿ`. -/
theorem norm_exp_sub_pow_le {C : E →L[ℝ] E} (hC : ‖C‖ ≤ 1) (x : E) (n : ℕ) : ‖exp ((n : ℝ) • (C - 1)) x - (C ^ n) x‖ ≤ n * ‖(C - 1) ((C - 1) x)‖ := by
  have h₁ : ‖exp (C - 1)‖ ≤ 1 := by simpa using norm_exp_sub_one_le hC zero_le_one
  have h₂ : Commute (exp (C - 1)) C := (((Commute.refl C).sub_left (Commute.one_left C))).exp_left
  rw [exp_natCast_smul]
  exact (norm_pow_sub_pow_le h₂ h₁ hC x n).trans (mul_le_mul_of_nonneg_left (norm_exp_sub_step_le hC x) n.cast_nonneg)

end Phi44Eps.Proofs.Semigroup
