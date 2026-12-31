module

public import SigmaModel.Proofs.Stiff.GaussianMoments.Comparison
public import SigmaModel.Proofs.Stiff.GaussianMoments.Law
public import SigmaModel.Statements.Stiff.GaussianParts

/-! # GaussianMoments (P2:L2717–2727)
The perturbed score identity and the normalized Gaussian truncations give the same moment
recursion through order two. The degree bounds in the recursion are independent of volume.
-/

public section

open MeasureTheory Finset Matrix MvPolynomial
open scoped ENNReal NNReal

namespace SigmaModel

open Stiff

theorem GaussianMoments.proof : GaussianMoments.Stmt := by
  intro k
  let p : ℝ≥0 := 2 * 2^(k + 18)
  have hp : (2 : ℝ≥0) ≤ p :=
    le_mul_of_one_le_right' (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
  have hp' : (2 : ℝ≥0∞) * 2^(k + 18) ≤ p := by simp [p]
  refine ⟨p, hp, ?_⟩
  intro Λ hΛ
  let M := max 1 Λ
  let K := M^(k + 18)
  let C := comparisonBound Λ k K (K * Λ)
  refine ⟨1 + |Λ * C|, by positivity, ?_⟩
  intro ι _ _ μ hμ A U V r t hA hrow ht ht₁ hU hV hUV hy hr hibp F hF hcoef
  have ht₃ : 0 ≤ t^3 := pow_nonneg ht _
  have hK : 0 ≤ K := pow_nonneg (zero_le_one.trans (le_max_left ..)) _
  have bounds : LawBounds μ r (k + 18) K (K * (Λ * t^3)) :=
    lawBounds_of_memLp μ r (k + 18) p hp' (le_max_left ..) (mul_nonneg hΛ.le ht₃)
      (fun i => ⟨(hy i).1, (hy i).2.trans (le_max_right ..)⟩) hr
  let L := monomialMean μ (fun _ => 1)
  have h1 : L 1 = 1 := by
    rw [(bounds.raw 1 (by simp)).2.1]
    simp
  have h := comparison A⁻¹ hA.inv.posSemidef hΛ.le ht ht₁ hrow U V hU hV hUV
    L (fun i => monomialMean μ (r i)) k hK (mul_nonneg hK hΛ.le) h1
    (fun P hP => (bounds.raw P hP).1)
    (fun j P hP => by
      simpa only [mul_assoc] using (bounds.error j P (by omega)).1)
    (fun i P hP => law_step μ A hA U V hU hV r t bounds hibp i P (by omega)) F hF
  have hfinal : |L F - approximation A⁻¹ U V t 2 F| ≤ (1 + |Λ * C|) * t^3 := by
    refine h.trans ?_
    calc
      coefficientSum F * (C * t^3) = (coefficientSum F * C) * t^3 := by ring
      _ ≤ (1 + |Λ * C|) * t^3 := by
        apply mul_le_mul_of_nonneg_right _ ht₃
        calc
          coefficientSum F * C ≤ |coefficientSum F * C| := le_abs_self _
          _ ≤ |Λ * C| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (coefficientSum_nonneg _), abs_of_pos hΛ]
            exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
          _ ≤ 1 + |Λ * C| := le_add_of_nonneg_left zero_le_one
  rw [approximation_formula, (bounds.raw F (by omega)).2.1] at hfinal
  exact hfinal

end SigmaModel
