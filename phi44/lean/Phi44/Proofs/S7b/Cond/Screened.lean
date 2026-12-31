module

public import Phi44.Proofs.S7b.Cond.Norm
import Phi44.Proofs.S7b.Cond.Variance
import Phi44.Proofs.S7b.Cond.Coarse
import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The screened Hessian estimate at the end of Proposition 7.9, paper line
1277. Test the force equation on the segment with the weighted mean itself. -/

open Finset MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The weighted screened form controls a coordinate by the spatial dual norm
of the force at the end of the segment. -/
public theorem cond_screened_force {W : TorusField N → ℝ} (hW : ContDiff ℝ ∞ W)
    {K : ℝ} (hK : 0 < K) (h0 : fderiv ℝ W 0 = 0)
    (w : TorusField N) (x : TorusSite N) (hw : w x = 1) (m : TorusField N)
    (hform : ∀ z v : TorusField N, condNormFour (fun i => w i * v i) ^ 2 ≤
      K * ∑ i, (w i ^ 2 * v i) * ∑ j, sitePartial i (sitePartial j W) z * v j) :
    |m x| ≤ K * condNormDual (fun i => w i * sitePartial i W m) := by
  let G (i : TorusSite N) := sitePartial i W
  let v (i : TorusSite N) := w i * m i
  let P (i : TorusSite N) := w i * G i m
  have hGs (i : TorusSite N) : ContDiff ℝ ∞ (G i) := HsBl.partial_contDiff hW (by simp) i
  let B (i : TorusSite N) (t : ℝ) :=
    ∑ j, sitePartial i (sitePartial j W) (t • m) * m j
  have hB (i : TorusSite N) : Continuous (B i) := continuous_finsetSum _ fun j _ =>
    (((HsBl.partial_contDiff (hGs j) (m := ∞) (by simp) i).continuous.comp
      (continuous_id.smul continuous_const))).mul continuous_const
  have hb (i : TorusSite N) (t : ℝ) :
      HasDerivAt (fun s : ℝ => G i (s • m)) (B i t) t := by
    have hh := cond_line_hasDeriv (G i) ((hGs i).differentiable (by simp)) 0 m t
    simp only [zero_add] at hh
    convert hh using 1
    exact sum_congr rfl fun j _ => by
      rw [mul_comm, show G i = sitePartial i W from rfl, HsBl.partial_comm (hW.of_le (by simp)) j i]
  have hi (i : TorusSite N) : ∫ t : ℝ in 0..1, B i t = G i m := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hb i t) ((hB i).intervalIntegrable 0 1),
      one_smul, zero_smul]
    rw [show G i 0 = 0 from by simp only [G, sitePartial, h0, zero_apply], sub_zero]
  let L := condNormFour v
  have hInt : IntervalIntegrable (fun t : ℝ => K * ∑ i, (w i ^ 2 * m i) * B i t) volume 0 1 :=
    ((continuous_finsetSum _ fun i _ => (hB i).const_mul _).const_mul _).intervalIntegrable 0 1
  have hm : L ^ 2 ≤ K * (∑ i, v i * P i) := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := L ^ 2)) hInt (fun t _ => hform (t • m) m)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => ((hB i).intervalIntegrable 0 1).const_mul _)] at hh
    simp only [sub_zero, one_smul] at hh
    refine hh.trans_eq (congrArg (K * ·) ?_)
    exact sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul, hi]; dsimp [v, P]; ring
  have hL : 0 ≤ L := by dsimp [L, condNormFour]; positivity
  have hNorm : |m x| ≤ L := by
    have hp := cond_eval_sq_le v x
    rw [← condNormFour_sq, show v x = m x from by simp only [v, hw, one_mul], ← sq_abs] at hp
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hL hp
  have hp : L ^ 2 ≤ K * (L * condNormDual P) :=
    hm.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cond_spatial_holder v P)) hK.le)
  by_cases h : 0 < L
  · exact hNorm.trans (le_of_mul_le_mul_right (by change L * L ≤ (K * condNormDual P) * L; convert hp using 1 <;> ring) h)
  · exact hNorm.trans ((le_of_not_gt h).trans (mul_nonneg hK.le (by unfold condNormDual; positivity)))

end Phi44.Proofs
