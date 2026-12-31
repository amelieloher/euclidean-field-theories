module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Smooth tests of a weighted sum of exponentials

For the mixed coordinate derivatives only the second derivative of the scalar
test contributes, as in the proof of Lemma 10.1.
-/

open Set

namespace KPZ.PeriodicComparison

private theorem abs_linear_sum_le {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (u : Fin n → ℝ) :
    |∑ i, a i * u i| ≤ (∑ i, a i) * ‖u‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (ha i), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (ha i)

/-- Derivative bounds and mixed sign for the test of the finite mass. -/
public theorem finite_mass_test {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < ∑ i, a i) (c : ℝ)
    {φ φ₁ φ₂ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (h₁ : ∀ z > 0, HasDerivAt φ (φ₁ z) z)
    (h₂ : ∀ z > 0, HasDerivAt φ₁ (φ₂ z) z)
    (hconc : ∀ z > 0, φ₂ z ≤ 0) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z > 0, |φ z| ≤ C ∧ z * |φ₁ z| ≤ C ∧ z ^ 2 * |φ₂ z| ≤ C) :
    let F (x : Fin n → ℝ) := φ (∑ i, a i * Real.exp (x i - c))
    ContDiff ℝ 2 F ∧ (∀ x, |F x| ≤ 2 * C) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ 2 * C) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 2 * C) ∧
      (∀ x j k, j ≠ k → fderiv ℝ (fderiv ℝ F) x (Pi.single j 1) (Pi.single k 1) ≤ 0) := by
  classical
  let L (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let W (i : Fin n) (x : Fin n → ℝ) := a i * Real.exp (x i - c)
  let Z (x : Fin n → ℝ) := ∑ i, W i x
  let D (x : Fin n → ℝ) := ∑ i, W i x • L i
  let H (x : Fin n → ℝ) := ∑ i, W i x • (L i).smulRight (L i)
  let F (x : Fin n → ℝ) := φ (Z x)
  change ContDiff ℝ 2 F ∧ _
  have hn (i : Fin n) (x : Fin n → ℝ) : 0 ≤ W i x := mul_nonneg (ha i) (Real.exp_pos _).le
  have hp (x : Fin n → ℝ) : 0 < Z x := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
      by_contra! h
      exact hs.not_ge (Finset.sum_nonpos fun i _ => h i)
    exact (mul_pos hi (Real.exp_pos _)).trans_le (Finset.single_le_sum (fun j _ => hn j x) (Finset.mem_univ i))
  have hW (i : Fin n) : ContDiff ℝ 2 (W i) := by
    exact contDiff_const.mul (Real.contDiff_exp.comp ((L i).contDiff.sub contDiff_const))
  have hZ : ContDiff ℝ 2 Z := by
    simpa only [Z, Finset.sum_apply] using (ContDiff.sum (s := Finset.univ) fun i _ => hW i)
  have hF : ContDiff ℝ 2 F := by
    rw [← contDiffOn_univ]
    exact hφ.comp hZ.contDiffOn fun x _ => hp x
  have hW' (i : Fin n) (x : Fin n → ℝ) : HasFDerivAt (W i) (W i x • L i) x := by
    change HasFDerivAt (a i • fun y => Real.exp (L i y - c)) _ x
    simpa only [W, L, ContinuousLinearMap.proj_apply, smul_smul, smul_eq_mul] using
      (((L i).hasFDerivAt.sub_const c).exp.const_smul (a i))
  have hZ' (x : Fin n → ℝ) : HasFDerivAt Z (D x) x := by
    rw [show Z = ∑ i, W i from funext fun _ => (Finset.sum_apply _ _ _).symm]
    exact HasFDerivAt.sum (u := Finset.univ) fun i _ => hW' i x
  have hD' (x : Fin n → ℝ) : HasFDerivAt D (H x) x := by
    have hh (i : Fin n) : HasFDerivAt (fun y => W i y • L i) (W i x • (L i).smulRight (L i)) x := by
      convert (hW' i x).smul_const (L i) using 1
      ext u v
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, smul_eq_mul]
    rw [show D = ∑ i, (fun y => W i y • L i) from
      funext fun y => by simp only [D, Finset.sum_apply]]
    exact HasFDerivAt.sum (u := Finset.univ) fun i _ => hh i
  have hF' (x : Fin n → ℝ) : fderiv ℝ F x = φ₁ (Z x) • D x :=
    ((h₁ (Z x) (hp x)).comp_hasFDerivAt x (hZ' x)).fderiv
  have hF'' (x : Fin n → ℝ) :
      fderiv ℝ (fderiv ℝ F) x =
        φ₁ (Z x) • H x + (φ₂ (Z x) • D x).smulRight (D x) := by
    rw [show fderiv ℝ F = fun y => φ₁ (Z y) • D y from funext hF']
    exact (((h₂ (Z x) (hp x)).comp_hasFDerivAt x (hZ' x)).smul (hD' x)).fderiv
  have hd (x : Fin n → ℝ) : ‖D x‖ ≤ Z x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hp x).le
    intro u
    simpa only [D, L, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Real.norm_eq_abs] using abs_linear_sum_le (fun i => hn i x) u
  have hh (x : Fin n → ℝ) : ‖H x‖ ≤ Z x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hp x).le
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hp x).le (norm_nonneg u))
    intro v
    have h := abs_linear_sum_le (fun i => hn i x) (fun i => u i * v i)
    simp only [H, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, L,
      ContinuousLinearMap.proj_apply, Real.norm_eq_abs]
    simp only [mul_assoc]
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (norm_mul_le u v) (hp x).le
  refine ⟨hF, fun x => (hb (Z x) (hp x)).1.trans (by linarith), ?_, ?_, ?_⟩
  · intro x
    rw [hF', norm_smul, Real.norm_eq_abs, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hd x) (abs_nonneg _)).trans
      ((hb (Z x) (hp x)).2.1.trans (by linarith))
  · intro x
    rw [hF'']
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two hC)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hbound {L' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} (u v : Fin n → ℝ) :
        |L' u v| ≤ ‖L'‖ * (‖u‖ * ‖v‖) := by
      rw [← Real.norm_eq_abs, ← mul_assoc]
      exact ((L' u).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (L'.le_opNorm u) (norm_nonneg v))
    have hdu (y : Fin n → ℝ) : |D x y| ≤ Z x * ‖y‖ := by
      rw [← Real.norm_eq_abs]
      exact ((D x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
    have h₁b : |φ₁ (Z x)| * |H x u v| ≤ C * (‖u‖ * ‖v‖) := calc
      _ ≤ |φ₁ (Z x)| * (Z x * (‖u‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left ((hbound u v).trans
          (mul_le_mul_of_nonneg_right (hh x) (by positivity))) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm |φ₁ (Z x)|]
        exact mul_le_mul_of_nonneg_right (hb _ (hp x)).2.1 (by positivity)
    have h₂b : |φ₂ (Z x)| * |D x u| * |D x v| ≤ C * (‖u‖ * ‖v‖) := calc
      _ ≤ |φ₂ (Z x)| * (Z x * ‖u‖) * (Z x * ‖v‖) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hdu u) (abs_nonneg _)) (hdu v)
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (hp x).le (norm_nonneg _)))
      _ = Z x ^ 2 * |φ₂ (Z x)| * (‖u‖ * ‖v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb _ (hp x)).2.2 (by positivity)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    refine (add_le_add h₁b h₂b).trans_eq ?_
    ring
  · intro x j k hjk
    have hDsingle (i : Fin n) : D x (Pi.single i 1) = W i x := by
      simp [D, sum_apply, smul_apply, L, Pi.single_apply, smul_eq_mul]
    have hHzero : H x (Pi.single j 1) (Pi.single k 1) = 0 := by
      simp [H, sum_apply, smul_apply, L, Pi.single_apply, smul_eq_mul, hjk]
    rw [hF'']
    simp only [add_apply, smul_apply, hHzero,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, hDsingle, mul_zero, zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hconc (Z x) (hp x)) (hn j x)) (hn k x)

end KPZ.PeriodicComparison
