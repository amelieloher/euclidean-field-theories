module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gronwall's inequality for an integral inequality with measurable data

If `n(x) ≤ e^{β(x)} n₀ + ∫ e^{β(x)-β(r)} (c(r) n(r) + φ(r)) dr` for all `x` in an interval, then the term with `c` may be absorbed in the exponential. The functions `n` and `φ` are only
integrable; the primitive is absolutely continuous. It is used for the norm of the solution of the evolution in Lemma 10.6 (iii) of the paper (line 3614).
-/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Phi44Eps.Proofs.KernelEvolution

private theorem gronwall_normalised {x₀ x₁ N₀ : ℝ} (hx : x₀ ≤ x₁) {N c ψ : ℝ → ℝ} (hc : Continuous c) (hc0 : ∀ r, 0 ≤ c r) (hN : IntervalIntegrable N volume x₀ x₁)
    (hψ : IntervalIntegrable ψ volume x₀ x₁) (h : ∀ x ∈ Icc x₀ x₁, N x ≤ N₀ + ∫ r in x₀..x, (c r * N r + ψ r)) :
    N x₁ ≤ Real.exp (∫ r in x₀..x₁, c r) * (N₀ + ∫ r in x₀..x₁, Real.exp (-∫ t in x₀..r, c t) * ψ r) := by
  let C : ℝ → ℝ := fun x => ∫ r in x₀..x, c r
  let E : ℝ → ℝ := fun x => Real.exp (-C x)
  let g : ℝ → ℝ := fun r => c r * N r + ψ r
  let I : ℝ → ℝ := fun x => N₀ + ∫ r in x₀..x, g r
  have hg : IntervalIntegrable g volume x₀ x₁ := (hN.continuousOn_mul hc.continuousOn).add hψ
  have hC (x : ℝ) : HasDerivAt C (c x) x := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hE (x : ℝ) : HasDerivAt E (E x * -c x) x := (hC x).neg.exp
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun x => (hE x).continuousAt
  have hE1 : ContDiff ℝ 1 E := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hE x).differentiableAt, ?_⟩
    rw [show deriv E = fun x => E x * -c x from funext fun x => (hE x).deriv]
    exact hEc.mul hc.neg
  have hI : AbsolutelyContinuousOnInterval I x₀ x₁ :=
    ((contDiff_const (c := N₀) : ContDiff ℝ 1 fun _ : ℝ => N₀).contDiffOn.absolutelyContinuousOnInterval).fun_add
      (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hW : AbsolutelyContinuousOnInterval (fun x => E x * I x) x₀ x₁ := hE1.contDiffOn.absolutelyContinuousOnInterval.fun_mul hI
  have h1 : ∫ r in x₀..x₁, deriv (fun x => E x * I x) r ≤ ∫ r in x₀..x₁, E r * ψ r := by
    refine intervalIntegral.integral_mono_ae_restrict hx hW.intervalIntegrable_deriv (hψ.continuousOn_mul hEc.continuousOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hg.ae_hasDerivAt_integral] with x hxm hd
    have hd' : HasDerivAt I (g x) x := (hd (by rwa [uIcc_of_le hx]) x₀ left_mem_uIcc).const_add N₀
    rw [show deriv (fun x => E x * I x) x = E x * -c x * I x + E x * g x from ((hE x).mul hd').deriv]
    have h2 : E x * (c x * N x) ≤ E x * (c x * I x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h x hxm) (hc0 x)) (Real.exp_nonneg _)
    simp only [g]
    linarith only [h2]
  rw [hW.integral_deriv_eq_sub] at h1
  have h0 : E x₀ * I x₀ = N₀ := by simp [E, C, I]
  rw [h0] at h1
  have h3 : I x₁ = Real.exp (C x₁) * (E x₁ * I x₁) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine (h x₁ (right_mem_Icc.2 hx)).trans ?_
  change I x₁ ≤ _
  rw [h3]
  exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (Real.exp_nonneg _)

/-- **Gronwall's inequality** for the integral inequality of a linear equation with the rate `β'` and the perturbation `c`. -/
public theorem gronwall_integral {x₀ x₁ n₀ : ℝ} (hx : x₀ ≤ x₁) {n c φ β : ℝ → ℝ} (hc : Continuous c) (hc0 : ∀ r, 0 ≤ c r) (hβ : Continuous β)
    (hn : IntervalIntegrable n volume x₀ x₁) (hφ : IntervalIntegrable φ volume x₀ x₁)
    (h : ∀ x ∈ Icc x₀ x₁, n x ≤ Real.exp (β x) * n₀ + ∫ r in x₀..x, Real.exp (β x - β r) * (c r * n r + φ r)) :
    n x₁ ≤ Real.exp (β x₁ + ∫ t in x₀..x₁, c t) * n₀ + ∫ r in x₀..x₁, Real.exp (β x₁ - β r + ∫ t in r..x₁, c t) * φ r := by
  have hb : Continuous fun r => Real.exp (-β r) := by fun_prop
  have key := gronwall_normalised (N₀ := n₀) (N := fun r => Real.exp (-β r) * n r) (ψ := fun r => Real.exp (-β r) * φ r) hx hc hc0 (hn.continuousOn_mul hb.continuousOn)
    (hφ.continuousOn_mul hb.continuousOn) fun x hxm => by
      have h1 := mul_le_mul_of_nonneg_left (h x hxm) (Real.exp_nonneg (-β x))
      refine h1.trans_eq ?_
      rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [← mul_assoc, ← Real.exp_add, show -β x + (β x - β r) = -β r by ring]
      ring
  have h2 := mul_le_mul_of_nonneg_left key (Real.exp_nonneg (β x₁))
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add, mul_add] at h2
  refine h2.trans_eq ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  have h3 : ∫ t in x₀..x₁, c t = (∫ t in x₀..r, c t) + ∫ t in r..x₁, c t :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable x₀ r) (hc.intervalIntegrable r x₁)).symm
  have h4 : β x₁ - β r + ∫ t in r..x₁, c t = β x₁ + (∫ t in x₀..x₁, c t) + -(∫ t in x₀..r, c t) + -β r := by rw [h3]; ring
  simp only [h4, Real.exp_add, mul_assoc]

end Phi44Eps.Proofs.KernelEvolution
