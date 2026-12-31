module

public import SigmaModel.Proofs.Spin.Source.PolynomialGlobal
public import SigmaModel.Proofs.Spin.Source.ActionReadout

/-!
# Uniform polynomial growth of the two action coefficients
L3472–L3487. The incident bound costs one volume factor in the
exceptional set estimate and no volume factor in connected covariances.
-/

public section

namespace SigmaModel.SpinSource

/-- A polynomial of degree at most four and its directional derivative
are bounded by the same fourth power of a radius controlling both arrays. -/
theorem polynomial_global_four {I : Type} [Fintype I] {m : ℕ} (hm : 0 < m) (hm' : m ≤ 4)
    (A : (Fin m → I) → ℝ) (z h : I → ℝ) (R B : ℝ)
    (hR : 1 ≤ R) (hz : 1 + ‖z‖ ≤ R) (hh : ‖h‖ ≤ R)
    (hB : ∑ v, |A v| ≤ B) :
    |spinWickEval A z| + |fderiv ℝ (spinWickEval A) z h| ≤ 5 * B * R ^ 4 := by
  have hB₀ : 0 ≤ B := (Finset.sum_nonneg fun v _ => abs_nonneg (A v)).trans hB
  have ha := wickEval_growth A z
  rw [Real.norm_eq_abs] at ha
  have hd := wick_direction_growth A z h
  have ha' : |spinWickEval A z| ≤ B * R ^ 4 := by
    refine ha.trans (mul_le_mul hB ?_ (by positivity) hB₀)
    exact (pow_le_pow_left₀ (by positivity) hz _).trans (pow_le_pow_right₀ hR hm')
  have hd' : |fderiv ℝ (spinWickEval A) z h| ≤ 4 * B * R ^ 4 := by
    refine hd.trans ?_
    have h₁ : (m : ℝ) * (∑ v, |A v|) ≤ 4 * B :=
      mul_le_mul (by exact_mod_cast hm') hB (by positivity) (by norm_num)
    have h₂ : ‖h‖ * (1 + ‖z‖) ^ (m - 1) ≤ R ^ 4 := by
      refine (mul_le_mul hh (pow_le_pow_left₀ (by positivity) hz _) (by positivity)
        (zero_le_one.trans hR)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hR (by omega)
    calc
      _ = ((m : ℝ) * ∑ v, |A v|) * (‖h‖ * (1 + ‖z‖) ^ (m - 1)) := by ring
      _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  linarith only [ha', hd']

/-- The actual joint polynomial value and score on the free chart have
polynomial growth with explicit coefficient and scale factors. -/
theorem joint_polynomial_growth {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (hm : 0 < m) (hm' : m ≤ 4) (A : (Fin m → I ⊕ J) → ℝ)
    (K σ : ℝ) (hK : 1 ≤ K) (hσ : 1 ≤ σ)
    (hB : ∑ v, |A v| ≤ K * σ ^ 20)
    (w v : J → ℝ) (h : I → ℝ)
    (hw : ‖w‖ ≤ K * σ ^ 20) (hv : ‖v‖ ≤ K * σ ^ 20) (hh : ‖h‖ ≤ K * σ ^ 20)
    (z : I → ℝ) :
    |spinWickEval A (Sum.elim z w)| +
      |fderiv ℝ (spinWickEval A) (Sum.elim z w) (Sum.elim h v)| ≤
      5 * K * (1 + K) ^ 4 * σ ^ 100 * (1 + ‖z‖) ^ 4 := by
  let R := (1 + K) * σ ^ 20 * (1 + ‖z‖)
  have hσp : 1 ≤ σ ^ 20 := one_le_pow₀ hσ
  have hR : 1 ≤ R := by
    dsimp [R]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
      hσp) (by linarith [norm_nonneg z])
  have hz : 1 + ‖Sum.elim z w‖ ≤ R := by
    have H := jointArray_norm_le (z,w)
    rw [Prod.norm_def] at H
    dsimp only [R]
    have h₁ : 0 ≤ ‖z‖ := norm_nonneg _
    have h₂ : 0 ≤ K * σ ^ 20 := by positivity
    have h₃ := mul_le_mul_of_nonneg_right hσp h₁
    have h₄ := mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hK)
    have h₅ : 0 ≤ ‖z‖ * σ ^ 20 := by positivity
    rcases le_total ‖z‖ ‖w‖ with hzw | hwz
    · rw [max_eq_right hzw] at H
      nlinarith only [H, hw, hσp, h₁, h₂, h₃, h₄, h₅]
    · rw [max_eq_left hwz] at H
      nlinarith only [H, hσp, h₁, h₂, h₃, h₄, h₅]
  have hh' : ‖Sum.elim h v‖ ≤ R := by
    have H := jointArray_norm_le (h,v)
    rw [Prod.norm_def] at H
    refine (H.trans (max_le hh hv)).trans ?_
    dsimp only [R]
    exact (mul_le_mul_of_nonneg_right (show K ≤ 1 + K by linarith) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg z]))
  refine (polynomial_global_four hm hm' A _ _ R _ hR hz hh' hB).trans_eq ?_
  dsimp only [R]
  rw [mul_pow, mul_pow, ← pow_mul]
  ring

/-- The fine polynomial and its translated derivative have the same
global growth estimate as the joint polynomial. -/
theorem fine_polynomial_growth {I : Type} [Fintype I] {m : ℕ}
    (hm : 0 < m) (hm' : m ≤ 4) (A : (Fin m → I) → ℝ)
    (K σ : ℝ) (hK : 1 ≤ K) (hσ : 1 ≤ σ)
    (hB : ∑ v, |A v| ≤ K * σ ^ 20) (h : I → ℝ)
    (hh : ‖h‖ ≤ K * σ ^ 20) (z : I → ℝ) :
    |spinWickEval A z| + |fderiv ℝ (spinWickEval A) z h| ≤
      5 * K * (1 + K) ^ 4 * σ ^ 100 * (1 + ‖z‖) ^ 4 := by
  let R := (1 + K) * σ ^ 20 * (1 + ‖z‖)
  have hσp : 1 ≤ σ ^ 20 := one_le_pow₀ hσ
  have hKp : 1 ≤ (1 + K) * σ ^ 20 :=
    one_le_mul_of_one_le_of_one_le (by linarith) hσp
  have hz : 1 + ‖z‖ ≤ R := le_mul_of_one_le_left (by positivity) hKp
  have hR : 1 ≤ R := (show (1 : ℝ) ≤ 1 + ‖z‖ by linarith [norm_nonneg z]).trans hz
  have hh' : ‖h‖ ≤ R := hh.trans ((mul_le_mul_of_nonneg_right
    (show K ≤ 1 + K by linarith) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg z])))
  refine (polynomial_global_four hm hm' A z h R _ hR hz hh' hB).trans_eq ?_
  dsimp only [R]
  rw [mul_pow, mul_pow, ← pow_mul]
  ring

end SigmaModel.SpinSource
