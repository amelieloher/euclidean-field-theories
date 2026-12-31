module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Ring

/-!
# Integral Grönwall inequality

For the applications in paper lines 5695 and 5705, the upper bound is an
affine function of the time primitive, so it is absolutely continuous.
The integrating factor yields the estimate at every time.
-/

open Filter MeasureTheory Set

namespace Phi44Eps.Proofs

public theorem integralGronwall : IntegralGronwall.Stmt := by
  intro f a C T hC hf hbound t ht
  have hfi : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (hf.mono_set (Icc_subset_Icc le_rfl ht.2))
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  let F (s : ℝ) := a + C * ∫ r in (0 : ℝ)..s, f r
  let E (s : ℝ) := Real.exp (-(C * s))
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval (f := fun _ : ℝ => a)).add
      ((hfi.absolutelyContinuousOnInterval_intervalIntegral h0).const_mul C)
  have hEd (s : ℝ) : HasDerivAt E (-(C * E s)) s := by
    have h := (((hasDerivAt_id s).const_mul C).neg.exp)
    convert h using 1
    · rfl
    · dsimp [E]
      ring
  have hE : AbsolutelyContinuousOnInterval E 0 t := by
    have h : ContDiff ℝ 1 E :=
      ((contDiff_const.mul contDiff_id).neg.exp)
    exact h.contDiffOn.absolutelyContinuousOnInterval
  let G (s : ℝ) := F s * E s
  have hG : AbsolutelyContinuousOnInterval G 0 t := hF.mul hE
  have hslope : deriv G ≤ᵐ[volume.restrict (Icc 0 t)] (fun _ => 0) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hfi.ae_hasDerivAt_integral] with s hd hs
    have hdF : HasDerivAt F (C * f s) s :=
      ((hd (uIcc_of_le ht.1 ▸ hs) 0 h0).const_mul C).const_add a
    have hle : f s ≤ F s := hbound s ⟨hs.1, hs.2.trans ht.2⟩
    change deriv (F * E) s ≤ 0
    rw [(hdF.mul (hEd s)).deriv]
    calc
      C * f s * E s + F s * -(C * E s) =
          (C * E s) * (f s - F s) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hC (Real.exp_pos _).le) (sub_nonpos.mpr hle)
  have hGle := intervalIntegral.integral_mono_ae_restrict ht.1 hG.intervalIntegrable_deriv
    (continuous_const.intervalIntegrable 0 t) hslope
  rw [hG.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hGle
  have hGt : G t ≤ a := by
    have hG0 : G 0 = a := by
      simp only [G, F, E, intervalIntegral.integral_same, mul_zero, add_zero, neg_zero,
        Real.exp_zero, mul_one]
    exact (sub_nonpos.mp hGle).trans_eq hG0
  have hFt : F t ≤ a * Real.exp (C * t) := by
    have h := mul_le_mul_of_nonneg_right hGt (Real.exp_pos (C * t)).le
    simpa only [G, E, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      using h
  exact (hbound t ht).trans hFt

end Phi44Eps.Proofs
