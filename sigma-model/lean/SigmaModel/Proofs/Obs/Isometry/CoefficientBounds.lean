module

public import SigmaModel.Proofs.Obs.Isometry.Convolution
public import SigmaModel.Proofs.Obs.Isometry.DepthZero
import Mathlib.Tactic.Ring

/-!
# Weighted coefficient budgets for corrected lifts (L996–L1000, L6816–L6821).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold

theorem dist_mono {A B : EdgeCoef} {a b M N : ℝ} (h : A.DistLe B a M)
    (hab : b ≤ a) (hMN : M ≤ N) : A.DistLe B b N := by
  intro S
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))) ?_).trans
    ((h S).trans hMN)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _

theorem dist_add {A B C D : EdgeCoef} {a M N : ℝ}
    (h₁ : A.DistLe B a M) (h₂ : C.DistLe D a N) :
    (A + C).DistLe (B + D) a (M + N) := by
  intro S
  have he (z : Lattice) (i j : Fin 2) :
      |(A + C) z i j - (B + D) z i j| ≤ |A z i j - B z i j| + |C z i j - D z i j| := by
    simp only [Pi.add_apply]
    rw [show A z i j + C z i j - (B z i j + D z i j) =
      (A z i j - B z i j) + (C z i j - D z i j) by ring]
    exact abs_add_le _ _
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he z i j)
    (Real.exp_pos _).le).trans ?_
  simp only [Finset.sum_add_distrib, mul_add]
  exact add_le_add (h₁ S) (h₂ S)

theorem dist_smul {A B : EdgeCoef} {a M : ℝ} (h : A.DistLe B a M) (t : ℝ) :
    (t • A).DistLe (t • B) a (|t| * M) := by
  intro S
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, ← Finset.mul_sum]
  simp_rw [mul_left_comm (Real.exp _), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h S) (abs_nonneg _)

theorem dist_sub_zero {A B : EdgeCoef} {a M : ℝ} (h : A.DistLe B a M) :
    (A - B).DistLe 0 a M := by
  simpa only [EdgeCoef.DistLe, Pi.sub_apply, Pi.zero_apply, sub_zero] using h

theorem dist_symm {A B : EdgeCoef} {a M : ℝ} (h : A.DistLe B a M) :
    B.DistLe A a M := by
  simpa only [EdgeCoef.DistLe, abs_sub_comm] using h

/-- A product difference is the sum of two mixed products. -/
theorem coefMul_difference {A A' B B' : EdgeCoef} {a M M' N N' t u : ℝ} (ha : 0 ≤ a)
    (hA : A.DistLe 0 a M) (hA' : A'.DistLe 0 a M')
    (hB : B.DistLe 0 a N) (hB' : B'.DistLe 0 a N')
    (hAd : A.DistLe A' a t) (hBd : B.DistLe B' a u) :
    (coefMul A B).DistLe (coefMul A' B') a (2 * t * N + 2 * M' * u) := by
  have hAB : coefMul A B - coefMul A' B' =
      coefMul (A - A') B + coefMul A' (B - B') := by
    apply edgeKer_injective
    have he₀ {K J : EdgeCoef} : edgeKer (K - J) = edgeKer K - edgeKer J := rfl
    have he₁ {K J : EdgeCoef} : edgeKer (K + J) = edgeKer K + edgeKer J := rfl
    rw [he₀, he₁, edgeKer_mul, edgeKer_mul, edgeKer_mul, edgeKer_mul, he₀, he₀,
      kernel_sub_mul (kernel_abs ha hA) (kernel_abs ha hA') (kernel_abs ha hB),
      kernel_mul_sub (kernel_abs ha hA') (kernel_abs ha hB) (kernel_abs ha hB')]
    abel
  have h := dist_add (coefMul_bound ha (dist_sub_zero hAd) hB)
    (coefMul_bound ha hA' (dist_sub_zero hBd))
  rw [← hAB, add_zero] at h
  simpa only [EdgeCoef.DistLe, Pi.sub_apply, Pi.zero_apply, sub_zero] using h

end SigmaModel.ObsIsometry
