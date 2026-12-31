module

public import SigmaModel.Proofs.Step.LowExpansion.FieldTaylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth moving-anchor tangent variables, L2231–L2236

The scaled tangent projection at the moving anchor has an explicit
smooth expression, including at zero. Its Gram products are functions
of the squared chart scale.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical LowExpansionAux
open scoped Topology

variable {n : ℕ} {Y : Type}

noncomputable def chartScalar (v : Amb n) (g : ℝ) : ℝ :=
  Real.sqrt (1-g^2*‖v‖^2)

noncomputable def chartSpin (e v : Amb n) (g : ℝ) : Amb n :=
  chartScalar v g • e + g • v

noncomputable def anchorCos (v w : Amb n) (g : ℝ) : ℝ :=
  chartScalar v g * chartScalar w g + g^2 * inner ℝ v w

/-- The formula for the scaled tangent projection extends to zero
without a division by the chart scale. -/
noncomputable def anchorField (e v w : Amb n) (g : ℝ) : Amb n :=
  (g*(‖v‖^2*chartScalar w g - chartScalar v g*inner ℝ v w)) • e +
    (w - anchorCos v w g • v)

theorem chartSpin_zero (e v : Amb n) : chartSpin e v 0 = e := by
  simp [chartSpin,chartScalar]

theorem anchorField_zero (e v w : Amb n) : anchorField e v w 0 = w-v := by
  simp [anchorField,anchorCos,chartScalar]

theorem chartSpin_smooth (e v : Amb n) (r : ℕ) :
    ContDiffAt ℝ r (chartSpin e v) 0 := by
  have hs : ContDiffAt ℝ r (fun g : ℝ => 1-g^2*‖v‖^2) 0 := by fun_prop
  have hs' := hs.sqrt (by norm_num)
  unfold chartSpin chartScalar
  fun_prop

theorem anchorField_smooth (e v w : Amb n) (r : ℕ) :
    ContDiffAt ℝ r (anchorField e v w) 0 := by
  have hv : ContDiffAt ℝ r (fun g : ℝ => 1-g^2*‖v‖^2) 0 := by fun_prop
  have hw : ContDiffAt ℝ r (fun g : ℝ => 1-g^2*‖w‖^2) 0 := by fun_prop
  have hv' := hv.sqrt (by norm_num)
  have hw' := hw.sqrt (by norm_num)
  unfold anchorField anchorCos chartScalar
  fun_prop

private theorem chartScalar_sq (v : Amb n) (g : ℝ) (h : g^2*‖v‖^2 ≤ 1) :
    chartScalar v g ^ 2 = 1-g^2*‖v‖^2 :=
  Real.sq_sqrt (sub_nonneg.mpr h)

theorem chartSpin_unit {e v : Amb n} {g : ℝ} (he : inner ℝ e e = 1)
    (hv : inner ℝ e v = 0) (h : g^2*‖v‖^2 ≤ 1) :
    inner ℝ (chartSpin e v g) (chartSpin e v g) = 1 := by
  have hv' : inner ℝ v e = 0 := (real_inner_comm _ _).trans hv
  unfold chartSpin
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, he,hv,hv',mul_zero,add_zero,
    zero_add,mul_one]
  rw [real_inner_self_eq_norm_sq]
  have hs := chartScalar_sq v g h
  nlinarith only [hs]

theorem chartSpin_inner {e v w : Amb n} (g : ℝ) (he : inner ℝ e e = 1)
    (hv : inner ℝ e v = 0) (hw : inner ℝ e w = 0) :
    inner ℝ (chartSpin e v g) (chartSpin e w g) = anchorCos v w g := by
  have hv' : inner ℝ v e = 0 := (real_inner_comm _ _).trans hv
  unfold chartSpin anchorCos
  rw [inner_add_left,inner_add_right,inner_add_right]
  simp only [real_inner_smul_left,real_inner_smul_right,he,hw,hv',mul_zero,add_zero,
    zero_add,mul_one]
  ring

/-- Exact reconstruction of the same physical spin from its moving anchor. -/
theorem anchor_reconstruction {e v w : Amb n} {g : ℝ} (h : g^2*‖v‖^2 ≤ 1) :
    chartSpin e w g =
      anchorCos v w g • chartSpin e v g + g • anchorField e v w g := by
  have hs := chartScalar_sq v g h
  let a := chartScalar v g
  let b := chartScalar w g
  let c := anchorCos v w g
  let k := g*(‖v‖^2*b-a*inner ℝ v w)
  have hc : c*a + g*k = b := by
    dsimp only [a,b,c,k]
    unfold anchorCos
    linear_combination chartScalar w g * hs
  change b • e + g • w = c • (a • e + g • v) + g • (k • e + (w - c • v))
  calc
    _ = (c*a+g*k) • e + g • w := by rw [hc]
    _ = _ := by module

/-- Orthogonality follows from reconstruction and the unit length of the
anchor, including at g=0 by the explicit formula. -/
theorem anchorField_tangent {e v w : Amb n} {g : ℝ} (he : inner ℝ e e = 1)
    (hv : inner ℝ e v = 0) (hw : inner ℝ e w = 0) (h : g^2*‖v‖^2 ≤ 1) :
    inner ℝ (chartSpin e v g) (anchorField e v w g) = 0 := by
  by_cases hg : g = 0
  · subst g
    rw [chartSpin_zero,anchorField_zero,inner_sub_right,hv,hw,sub_self]
  · have hrec := congrArg (inner ℝ (chartSpin e v g) ·)
      (anchor_reconstruction (e := e) (w := w) h)
    rw [chartSpin_inner g he hv hw,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,chartSpin_unit he hv h,mul_one] at hrec
    have hzero : g*inner ℝ (chartSpin e v g) (anchorField e v w g) = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left hg

theorem anchorCos_near (v w : Amb n) : ∀ᶠ g in 𝓝 0, 0 ≤ anchorCos v w g := by
  have hv : ContDiffAt ℝ 0 (fun g : ℝ => 1-g^2*‖v‖^2) 0 := by fun_prop
  have hw : ContDiffAt ℝ 0 (fun g : ℝ => 1-g^2*‖w‖^2) 0 := by fun_prop
  have hc : ContinuousAt (anchorCos v w) 0 := by
    unfold anchorCos chartScalar
    fun_prop
  have h0 : anchorCos v w 0 = 1 := by simp [anchorCos,chartScalar]
  have hnear := continuousAt_const.eventually_lt hc (by rw [h0]; norm_num :
    (0:ℝ) < anchorCos v w 0)
  exact hnear.mono fun _ h => h.le

theorem moving_chart_read {e v w : Amb n} {g : ℝ} (he : inner ℝ e e = 1)
    (hv : inner ℝ e v = 0) (hw : inner ℝ e w = 0)
    (h₁ : g^2*‖v‖^2 ≤ 1) (h₂ : g^2*‖w‖^2 ≤ 1)
    (hc : 0 ≤ anchorCos v w g) :
    chartSpin (chartSpin e v g) (anchorField e v w g) g = chartSpin e w g := by
  have hrec := anchor_reconstruction (e := e) (w := w) h₁
  have hnorm := congrArg (fun z : Amb n => inner ℝ z z) hrec
  rw [chartSpin_unit he hw h₂] at hnorm
  have ht := anchorField_tangent he hv hw h₁
  have ht' : inner ℝ (anchorField e v w g) (chartSpin e v g) = 0 :=
    (real_inner_comm _ _).trans ht
  rw [inner_add_left,inner_add_right,inner_add_right] at hnorm
  simp only [real_inner_smul_left,real_inner_smul_right,chartSpin_unit he hv h₁,ht,ht',
    mul_zero,add_zero,zero_add,mul_one] at hnorm
  rw [real_inner_self_eq_norm_sq] at hnorm
  have hc' : chartScalar (anchorField e v w g) g = anchorCos v w g := by
    unfold chartScalar
    rw [show 1-g^2*‖anchorField e v w g‖^2 = anchorCos v w g^2 by nlinarith only [hnorm],
      Real.sqrt_sq_eq_abs,abs_of_nonneg hc]
  unfold chartSpin
  rw [hc']
  exact hrec.symm

end SigmaModel.DriftTorusMatch
