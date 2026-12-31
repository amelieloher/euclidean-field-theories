module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar inequalities at the end of Lemma 12.2

In paper lines 4019–4025 the shift, the deviation at zero, and the
Laplacian term are all estimated using one shifted curvature.
The spin link comparison in line 3928 uses the same curvature.
-/

open Real

namespace Phi44.Proofs

private theorem metric_coupling_sqnorm_le {n g q : ℝ} (hn : 0 ≤ n) (hg : 0 ≤ g)
    (hg₁ : g ≤ 1) (hq : g * n ≤ q) :
    g * n ≤ √n * √q := by
  have hq₀ : 0 ≤ q := (mul_nonneg hg hn).trans hq
  have hgg : g * g ≤ g := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg₁ hg
  have h : g ^ 2 * n ≤ q := (mul_le_mul_of_nonneg_right (by rwa [sq]) hn).trans hq
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow, mul_pow, sq_sqrt hn, sq_sqrt hq₀, pow_two n, ← mul_assoc]
  simpa only [mul_comm q n] using mul_le_mul_of_nonneg_right h hn

/-- The arithmetic of Step 7, with `n = ∑ v²` and `q` the increased
shifted curvature. -/
public theorem metric_finish_nonnegative_level {n g q D A B K L P₀ Pφ ℓ : ℝ}
    (hn : 0 ≤ n) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hq : g * n ≤ q)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hupper : q ≤ K * n) (hlap : ℓ ≤ L * q)
    (hzero : P₀ ≤ n + D * (g * n) + B * ℓ)
    (hshift : Pφ - P₀ ≤ A * √n * √q) :
    Pφ ≤ n + (A + D + B * L * √K) * √n * √q := by
  have hq₀ : 0 ≤ q := (mul_nonneg hg hn).trans hq
  have hsmall := metric_coupling_sqnorm_le hn hg hg₁ hq
  have hcurv : q ≤ √K * √n * √q := by
    calc
      q = √q * √q := (mul_self_sqrt hq₀).symm
      _ ≤ √(K * n) * √q := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hupper) (sqrt_nonneg _)
      _ = _ := by rw [sqrt_mul hK]
  have hlap' := hlap.trans (mul_le_mul_of_nonneg_left hcurv hL)
  have hB' := mul_le_mul_of_nonneg_left hlap' hB
  have hD' := mul_le_mul_of_nonneg_left hsmall hD
  linarith only [hzero, hshift, hB', hD',
    show (A + D + B * L * √K) * √n * √q =
      A * √n * √q + D * (√n * √q) + B * (L * (√K * √n * √q)) by ring]

/-- Absorb the spin-link factor from line 3928 after enlarging the
curvature constant to the bare-coupling bound. -/
public theorem metric_finish_spin_level {n g q P Pspin A B : ℝ}
    (hn : 0 ≤ n) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hq : g * n ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : P ≤ n + A * √n * √q)
    (hspin : Pspin ≤ (1 + B * g) ^ 2 * P) :
    Pspin ≤ n + (2 * B + B ^ 2 + (1 + B) ^ 2 * A) * √n * √q := by
  have hsmall := metric_coupling_sqnorm_le hn hg hg₁ hq
  have hgg : g ^ 2 ≤ g := by
    simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right hg₁ hg
  have hpoly : (1 + B * g) ^ 2 ≤ 1 + (2 * B + B ^ 2) * g := by
    nlinarith only [mul_le_mul_of_nonneg_left hgg (sq_nonneg B)]
  have hsquare : (1 + B * g) ^ 2 ≤ (1 + B) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left hg₁ hB) 1
  have h₁ := mul_le_mul_of_nonneg_right hpoly hn
  have h₂ := mul_le_mul_of_nonneg_right hsquare (show 0 ≤ A * √n * √q by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2 * B + B ^ 2 by positivity)
  have h₄ := hspin.trans (mul_le_mul_of_nonneg_left hP (sq_nonneg _))
  linarith only [h₁, h₂, h₃, h₄,
    show (2 * B + B ^ 2 + (1 + B) ^ 2 * A) * √n * √q =
      (2 * B + B ^ 2) * (√n * √q) + (1 + B) ^ 2 * (A * √n * √q) by ring]

end Phi44.Proofs
