module

public import Phi44.Defs.S1011.Chains
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-! Pairing an observable derivative with a field in the conditional second norm
(paper lines 3490–3492 and 3498–3503). -/

open Finset MeasureTheory

namespace Phi44.Proofs

private theorem chains_L2_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    (∫ ω, |U ω| * |V ω| ∂μ) ≤ lpNorm U 2 μ * lpNorm V 2 μ := by
  have hc : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq hc (he.symm ▸ hU) (he.symm ▸ hV)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hU.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hV.aestronglyMeasurable]
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, one_div] using h

/-- The expected pairing with a derivative is bounded by the star weights
times the two second norms at the corresponding sites. -/
public theorem chains_star_pair {X : Type*} [Fintype X] [DecidableEq X]
    {μ : Measure (X → ℝ)} {F : (X → ℝ) → ℝ} {f : X → X → ℝ}
    (hf : IsStarBound F f) {U : (X → ℝ) → X → ℝ}
    (hU : ∀ x, MemLp (fun φ => U φ x) 2 μ)
    (hE : ∀ z, MemLp (fun φ => Real.exp (4 * |φ z|)) 2 μ)
    (hI : Integrable (fun φ => ∑ x, U φ x * sitePartial x F φ) μ) :
    |∫ φ, ∑ x, U φ x * sitePartial x F φ ∂μ| ≤
      ∑ x, ∑ z, f x z * (lpNorm (fun φ => U φ x) 2 μ *
        lpNorm (fun φ => Real.exp (4 * |φ z|)) 2 μ) := by
  let G (x z : X) (φ : X → ℝ) := f x z * (|U φ x| * Real.exp (4 * |φ z|))
  have hG (x z) : Integrable (G x z) μ :=
    ((hU x).norm.integrable_mul (hE z)).const_mul _
  have hSum (x) : Integrable (fun φ => ∑ z, G x z φ) μ :=
    integrable_finsetSum univ fun z _ => hG x z
  have hpoint (φ : X → ℝ) : |∑ x, U φ x * sitePartial x F φ| ≤ ∑ x, ∑ z, G x z φ := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hf.2.2 x φ) (abs_nonneg _)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun z _ => by unfold G; rw [mul_left_comm]
  refine abs_integral_le_integral_abs.trans ((integral_mono hI.abs
    (integrable_finsetSum univ fun x _ => hSum x) hpoint).trans ?_)
  rw [integral_finsetSum univ (fun x _ => hSum x)]
  refine sum_le_sum fun x _ => ?_
  rw [integral_finsetSum univ (fun z _ => hG x z)]
  refine sum_le_sum fun z _ => ?_
  unfold G
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hf.2.1 x z)
  simpa only [abs_of_nonneg (Real.exp_nonneg _)] using chains_L2_pair (hU x) (hE z)

end Phi44.Proofs
