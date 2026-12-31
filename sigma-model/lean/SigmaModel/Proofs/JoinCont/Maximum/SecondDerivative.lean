module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # The necessary second-derivative test along a line

At a local maximum along a line of a `C²` function plus a quadratic in the line
parameter, the first derivative of the sum vanishes and its second derivative is
nonpositive. Used for `JoinContHalfSpaceMaximum.Stmt` (P2:L4111–4125).
-/

public section

open Filter Topology

namespace SigmaModel.JoinContHalfSpaceMaximum

/-- A local maximum of a function of one real variable has nonpositive second
derivative, if the function is continuous there. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {t : ℝ}
    (hmax : IsLocalMax g t) (hg : ContinuousAt g t) : deriv (deriv g) t ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hg
  have heq : g =ᶠ[𝓝 t] fun _ => g t := by
    filter_upwards [hmax, hmin] with s h₁ h₂
    exact le_antisymm h₁ h₂
  have hd : deriv g =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [heq.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, deriv_const]
  rw [hd.deriv_eq, deriv_const] at hpos
  exact (lt_irrefl 0) hpos

/-- Derivative tests along the line `t ↦ z + t • v`, for a `C²` function `f`
plus the quadratic `b * t + c * t ^ 2`. -/
theorem line_derivative_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z v : E} {b c : ℝ} (hf : ContDiffAt ℝ 2 f z)
    (hmax : IsLocalMax (fun t : ℝ => f (z + t • v) + (b * t + c * t ^ 2)) 0) :
    fderiv ℝ f z v + b = 0 ∧ iteratedFDeriv ℝ 2 f z ![v, v] + 2 * c ≤ 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hquad : ∀ t : ℝ, HasDerivAt (fun s : ℝ => b * s + c * s ^ 2) (b + 2 * c * t) t := by
    intro t
    refine (((hasDerivAt_id t).const_mul b).add
      (((hasDerivAt_id t).pow 2).const_mul c)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    ring
  have hz : z + (0 : ℝ) • v = z := by simp
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (z + t • v) := by
    refine (hline 0).continuousAt.eventually (p := ContDiffAt ℝ 2 f) ?_
    rw [show (fun s : ℝ => z + s • v) 0 = z from hz]
    exact hf.eventually (by simp)
  have hg : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt
      (fun s : ℝ => f (z + s • v) + (b * s + c * s ^ 2))
      (fderiv ℝ f (z + t • v) v + (b + 2 * c * t)) t := by
    filter_upwards [hev] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)).add (hquad t)
  have h0 := hg.self_of_nhds
  have hfirst := hmax.hasDerivAt_eq_zero h0
  rw [hz, mul_zero, add_zero] at hfirst
  refine ⟨hfirst, ?_⟩
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + (0 : ℝ) • v) := by
    rw [hz]
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hsecond : HasDerivAt
      (fun t : ℝ => fderiv ℝ f (z + t • v) v + (b + 2 * c * t))
      (fderiv ℝ (fderiv ℝ f) z v v + 2 * c) 0 := by
    have h0' : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v))
        (fderiv ℝ (fderiv ℝ f) z v) 0 := hD.comp_hasDerivAt (0 : ℝ) (hline 0)
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v) v)
        (fderiv ℝ (fderiv ℝ f) z v v) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0'
    have h2 : HasDerivAt (fun t : ℝ => b + 2 * c * t) (2 * c) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).const_add b).congr_deriv (mul_one _)
    exact h1.add h2
  have heq : deriv (fun s : ℝ => f (z + s • v) + (b * s + c * s ^ 2)) =ᶠ[𝓝 0]
      fun t : ℝ => fderiv ℝ f (z + t • v) v + (b + 2 * c * t) := by
    filter_upwards [hg] with t ht
    exact ht.deriv
  have h := deriv_deriv_nonpos_of_isLocalMax hmax h0.continuousAt
  rw [heq.deriv_eq, hsecond.deriv] at h
  simpa [iteratedFDeriv_two_apply] using h

end SigmaModel.JoinContHalfSpaceMaximum
