module

public import Phi44Eps.Statements.Foundations.FndA.OneSite
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts

/-!
# A bound of the second moments by the row sums

Paper `paper/phi44eps.tex`, line 983. The target is `secondMomentByRowSum`: integration by parts with `F = φ(x)` at a site `x` where `m = E[φ(x)²]` is largest gives
`g m² ≤ g E[φ(x)⁴] ≤ 1 + Km + H√m`, and `m ↦ (1 + Km + H√m)/m²` decreases.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open OneSite

/-- The function `(1 + Km + H√m)/m²` decreases, so its superlevel set `{≥ g}` ends before every `M` at which it is at most `g`. -/
private theorem le_of_quartic {G K H m M : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hM : 0 < M) (hm : G * m ^ 2 ≤ 1 + K * m + H * √m)
    (hGM : 1 + K * M + H * √M ≤ G * M ^ 2) : m ≤ M := by
  by_contra! hlt
  have hs : 0 < √M := Real.sqrt_pos.mpr hM
  have hr : √M < √m := Real.sqrt_lt_sqrt hM.le hlt
  have eM : √M ^ 2 = M := Real.sq_sqrt hM.le
  have em : √m ^ 2 = m := Real.sq_sqrt (hM.trans hlt).le
  have eM4 : √M ^ 4 = M ^ 2 := by rw [show √M ^ 4 = (√M ^ 2) ^ 2 by ring, eM]
  have em4 : √m ^ 4 = m ^ 2 := by rw [show √m ^ 4 = (√m ^ 2) ^ 2 by ring, em]
  have h1 : M ^ 2 < m ^ 2 := by gcongr
  have h2 : M ^ 2 * m ≤ m ^ 2 * M := by nlinarith [mul_pos hM (hM.trans hlt)]
  have h3 : M ^ 2 * √m ≤ m ^ 2 * √M := by
    have : √M ^ 3 ≤ √m ^ 3 := by gcongr
    calc M ^ 2 * √m = (√M * √m) * √M ^ 3 := by rw [← eM4]; ring
      _ ≤ (√M * √m) * √m ^ 3 := by gcongr
      _ = m ^ 2 * √M := by rw [← em4]; ring
  have h4 := mul_le_mul_of_nonneg_left hm (sq_nonneg M)
  have h5 := mul_le_mul_of_nonneg_left hGM (sq_nonneg m)
  have h6 := mul_le_mul_of_nonneg_left h2 hK
  have h7 := mul_le_mul_of_nonneg_left h3 hH
  linarith

/-- The second moments are bounded by the row sums of the matrix, uniformly in the size of `X` (F12, I1). -/
theorem secondMomentByRowSum : Phi44Eps.SecondMomentByRowSum.Stmt := by
  classical
  intro X _ g b J h K H M hg ht hJ hK hH hM hGM x₀
  have := isProbabilityMeasure_ferroLaw hg b J h
  set μ := ferroLaw g b J h with hμ
  have hpow : ∀ (x : X) (n : ℕ), Integrable (fun φ : X → ℝ => φ x ^ n) μ := fun x n =>
    integrable_ferroLaw hg b J h (by fun_prop) (expBounded_pow (expBounded_apply x) n)
  have h1i : ∀ x : X, Integrable (fun φ : X → ℝ => φ x) μ := fun x => integrable_ferroLaw hg b J h (by fun_prop) (expBounded_apply x)
  have h2i : ∀ x y : X, Integrable (fun φ : X → ℝ => φ x * φ y) μ := fun x y =>
    integrable_ferroLaw hg b J h (by fun_prop) (expBounded_mul (expBounded_apply x) (expBounded_apply y))
  refine ⟨hpow x₀ 2, ?_⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun x : X => ∫ φ, φ x ^ 2 ∂μ) ⟨x₀, Finset.mem_univ _⟩
  refine (hx x₀ (Finset.mem_univ _)).trans ?_
  set m := ∫ φ, φ x ^ 2 ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun φ => sq_nonneg _
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun y _ => abs_nonneg _).trans (hK x)
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH x)
  -- integration by parts with `F = φ(x)`
  have ibp : (1 : ℝ) = g.toReal * ∫ φ, φ x ^ 4 ∂μ - ∑ y, J x y * ∫ φ, φ x * φ y ∂μ - h x * ∫ φ, φ x ∂μ := by
    have := (siteIntegrationByParts X g b J h hg ht hJ x (fun φ => φ x) (fun _ => 1) (by fun_prop) (by fun_prop) (expBounded_apply x)
      (expBounded_const 1) fun φ => by simpa only [Function.update_self] using hasDerivAt_id' (φ x)).2.2
    rw [← hμ] at this
    have e : ∀ φ : X → ℝ, φ x * (g.toReal * φ x ^ 3 - ∑ y, J x y * φ y - h x) =
        g.toReal * φ x ^ 4 - ∑ y, J x y * (φ x * φ y) - h x * φ x := fun φ => by
      rw [mul_sub, mul_sub, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · exact Finset.sum_congr rfl fun y _ => by ring
      · ring
    have i1 := (hpow x 4).const_mul g.toReal
    have i2 : Integrable (fun φ : X → ℝ => ∑ y, J x y * (φ x * φ y)) μ := integrable_finsetSum _ fun y _ => (h2i x y).const_mul _
    have i12 : Integrable (fun φ : X → ℝ => g.toReal * φ x ^ 4 - ∑ y, J x y * (φ x * φ y)) μ := i1.sub i2
    simp only [e] at this
    rw [integral_sub i12 ((h1i x).const_mul _), integral_sub i1 i2, integral_finsetSum _ fun y _ => (h2i x y).const_mul _] at this
    simpa only [integral_const_mul, integral_const, probReal_univ, one_smul] using this
  have jensen : ∀ F : (X → ℝ) → ℝ, Integrable F μ → Integrable (fun φ => F φ ^ 2) μ → (∫ φ, F φ ∂μ) ^ 2 ≤ ∫ φ, F φ ^ 2 ∂μ := fun F h1 h2 => by
    set a := ∫ φ, F φ ∂μ with ha
    have h3 : 0 ≤ ∫ φ, (F φ ^ 2 - 2 * a * F φ + a ^ 2) ∂μ := integral_nonneg fun φ => by
      have := sq_nonneg (F φ - a)
      simp only [Pi.zero_apply]
      linarith
    have h4 : Integrable (fun φ => F φ ^ 2 - 2 * a * F φ) μ := h2.sub (h1.const_mul _)
    rw [integral_add h4 (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul, ← ha] at h3
    simp only [integral_const, probReal_univ, one_smul] at h3
    linarith
  have h4 : m ^ 2 ≤ ∫ φ, φ x ^ 4 ∂μ := by
    have := jensen (fun φ => φ x ^ 2) (hpow x 2) (by simpa only [← pow_mul] using hpow x 4)
    simpa only [← pow_mul] using this
  have h5 : ∀ y, |∫ φ, φ x * φ y ∂μ| ≤ m := fun y => by
    have hy : ∫ φ, φ y ^ 2 ∂μ ≤ m := hx y (Finset.mem_univ _)
    calc |∫ φ, φ x * φ y ∂μ| ≤ ∫ φ, |φ x * φ y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ φ, (φ x ^ 2 + φ y ^ 2) / 2 ∂μ := by
        refine integral_mono (h2i x y).abs (((hpow x 2).add (hpow y 2)).div_const 2) fun φ => ?_
        rw [abs_mul, ← sq_abs (φ x), ← sq_abs (φ y)]
        linarith [sq_nonneg (|φ x| - |φ y|)]
      _ = (m + ∫ φ, φ y ^ 2 ∂μ) / 2 := by rw [integral_div, integral_add (hpow x 2) (hpow y 2)]
      _ ≤ m := by linarith
  have h6 : |∫ φ, φ x ∂μ| ≤ √m := Real.abs_le_sqrt (jensen _ (h1i x) (hpow x 2))
  have h7 : ∑ y, J x y * ∫ φ, φ x * φ y ∂μ ≤ K * m := by
    calc ∑ y, J x y * ∫ φ, φ x * φ y ∂μ ≤ ∑ y, |J x y| * m := Finset.sum_le_sum fun y _ =>
          (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h5 y) (abs_nonneg _)))
      _ ≤ K * m := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hK x) hm0
  have h8 : h x * ∫ φ, φ x ∂μ ≤ H * √m :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (hH x) h6 (abs_nonneg _) hH0))
  have h9 := mul_le_mul_of_nonneg_left h4 (ENNReal.toReal_nonneg (a := g))
  exact le_of_quartic hK0 hH0 hM (by linarith) hGM

end Phi44Eps.Proofs
