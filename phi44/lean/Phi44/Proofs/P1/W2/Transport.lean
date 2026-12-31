module

public import Phi44.Defs.P1.Continuum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The cost triangle inequality used after gluing at paper line 3405. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

variable {s : ℝ} {Q : Set (Fin 4 → ℝ)}

private theorem sqrt_sq (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem sqrt_div_sq (x y : ℝ≥0∞) :
    ((x ^ (2 : ℕ)) / (y ^ (2 : ℕ))) ^ (1 / 2 : ℝ) = x / y := by
  rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), sqrt_sq, sqrt_sq]

private theorem ofReal_sub_sq (x y : ℝ) :
    ENNReal.ofReal ((x - y) ^ 2) = ENNReal.ofReal |x - y| ^ (2 : ℕ) := by
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The square-root cost is the supremum of the absolute evaluation ratios. -/
theorem dualDist_eq_iSup (U V : SobolevDual s Q) :
    sobolevDualDistSq U V ^ (1 / 2 : ℝ) =
      ⨆ u : TestFn Q, ENNReal.ofReal |U.1 u - V.1 u| / sobolevNorm s u := by
  let d := ⨆ u : TestFn Q, ENNReal.ofReal |U.1 u - V.1 u| / sobolevNorm s u
  refine le_antisymm ?_ (iSup_le fun u => ?_)
  · change _ ≤ d
    rw [← sqrt_sq d, ENNReal.rpow_le_rpow_iff (by norm_num)]
    refine iSup_le fun u => ?_
    rw [ofReal_sub_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
      ← ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_natCast]
    exact pow_le_pow_left' (le_iSup (fun u : TestFn Q =>
      ENNReal.ofReal |U.1 u - V.1 u| / sobolevNorm s u) u) _
  · have h := le_iSup (fun v : TestFn Q => ENNReal.ofReal ((U.1 v - V.1 v) ^ 2) /
      sobolevNorm s v ^ 2) u
    have h' := ENNReal.rpow_le_rpow h (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rwa [ofReal_sub_sq, sqrt_div_sq] at h'

/-- Pointwise triangle inequality for the square-root cost. -/
theorem dualDist_triangle (U V W : SobolevDual s Q) :
    sobolevDualDistSq U W ^ (1 / 2 : ℝ) ≤
      sobolevDualDistSq U V ^ (1 / 2 : ℝ) + sobolevDualDistSq V W ^ (1 / 2 : ℝ) := by
  simp only [dualDist_eq_iSup]
  refine iSup_le fun u => ?_
  have h := ENNReal.ofReal_le_ofReal (abs_sub_le (U.1 u) (V.1 u) (W.1 u))
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h
  calc
    _ ≤ (ENNReal.ofReal |U.1 u - V.1 u| + ENNReal.ofReal |V.1 u - W.1 u|) / sobolevNorm s u :=
      ENNReal.div_le_div h le_rfl
    _ = _ + _ := by simp only [div_eq_mul_inv, add_mul]
    _ ≤ _ := add_le_add (le_iSup (fun v : TestFn Q =>
      ENNReal.ofReal |U.1 v - V.1 v| / sobolevNorm s v) u) (le_iSup (fun v : TestFn Q =>
      ENNReal.ofReal |V.1 v - W.1 v| / sobolevNorm s v) u)

/-- A coupling yields an upper bound on the quadratic transport distance. -/
theorem dualWasserstein2_le_of_coupling {P₁ P₂ : Measure (SobolevDual s Q)}
    {π : Measure (SobolevDual s Q × SobolevDual s Q)} (hπ : IsCoupling π P₁ P₂) :
    dualWasserstein2 P₁ P₂ ≤ (∫⁻ z, sobolevDualDistSq z.1 z.2 ∂π) ^ (1 / 2 : ℝ) := by
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply (iInf_le _ π).trans (iInf_le _ hπ)

end Phi44.Proofs.W2
