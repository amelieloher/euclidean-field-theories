module

public import SigmaModel.Proofs.Stiff.Interpolation.PolyJets
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# ConditionalInterpolation: derivatives along lines
Second derivatives and convexity, used for the site terms of P2:L2538–2557.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

theorem line_hasDerivAt (hf : Differentiable ℝ f) (u h : E) (t : ℝ) :
    HasDerivAt (fun t => f (u + t • h)) (fderiv ℝ f (u + t • h) h) t := by
  have hl : HasDerivAt (fun t : ℝ => u + t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add u
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hl

theorem line_deriv (hf : Differentiable ℝ f) (u h : E) :
    deriv (fun t : ℝ => f (u + t • h)) = fun t => fderiv ℝ f (u + t • h) h :=
  funext fun t => (line_hasDerivAt hf u h t).deriv

theorem line_hasDerivAt_two (hf : ContDiff ℝ 2 f) (u h : E) (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ f (u + t • h) h)
      (fderiv ℝ (fderiv ℝ f) (u + t • h) h h) t := by
  have h1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hl : HasDerivAt (fun t : ℝ => u + t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add u
  have h2 := (h1 _).hasFDerivAt.comp_hasDerivAt t hl
  exact (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt t h2

theorem line_second (hf : ContDiff ℝ 2 f) (u h : E) :
    deriv (deriv (fun t : ℝ => f (u + t • h))) 0 = fderiv ℝ (fderiv ℝ f) u h h := by
  rw [line_deriv (hf.differentiable (by simp))]
  simpa using (line_hasDerivAt_two hf u h 0).deriv

theorem line_convex (hc : ConvexOn ℝ univ f) (u h : E) :
    ConvexOn ℝ univ (fun t : ℝ => f (u + t • h)) := by
  have h' := hc.comp_affineMap (AffineMap.lineMap (k := ℝ) u (u + h))
  rw [preimage_univ] at h'
  refine h'.congr fun t _ => ?_
  simp [AffineMap.lineMap_apply_module', add_comm]

theorem second_nonneg (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ univ f) (u h : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) u h h := by
  have hd := hf.differentiable (by simp)
  have hm : Monotone (deriv (fun t : ℝ => f (u + t • h))) := by
    rw [← monotoneOn_univ]
    exact (line_convex hc u h).monotoneOn_deriv
      fun t _ => (line_hasDerivAt hd u h t).differentiableAt
  rw [← line_second hf]
  exact hm.deriv_nonneg

/-- The tangent line lies below a differentiable convex function. -/
theorem convex_gradient (hf : Differentiable ℝ f) (hc : ConvexOn ℝ univ f) (u v : E) :
    f u + fderiv ℝ f u (v - u) ≤ f v := by
  have h := (line_convex hc u (v - u)).le_slope_of_hasDerivAt (x := 0) (y := 1)
    (mem_univ _) (mem_univ _) zero_lt_one (line_hasDerivAt hf u (v - u) 0)
  simp only [slope_def_field, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero,
    div_one] at h
  linarith

/-- A nonnegative symmetric form with bounded diagonal is bounded. -/
theorem form_bound (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ h k, B h k = B k h) {M : ℝ}
    (h0 : ∀ h, 0 ≤ B h h) (hM : ∀ h, B h h ≤ M * ‖h‖ ^ 2) (hM0 : 0 ≤ M) (h k : E) :
    |B h k| ≤ M * ‖h‖ * ‖k‖ := by
  have unit : ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |B a b| ≤ M := by
    intro a b ha hb
    have hsq : ∀ c : E, ‖c‖ ≤ 1 → B c c ≤ M := fun c hc =>
      (hM c).trans (mul_le_of_le_one_right hM0 (pow_le_one₀ (norm_nonneg _) hc))
    have hp := h0 (a + b)
    have hm := h0 (a - b)
    simp only [map_add, map_sub, add_apply, sub_apply, hs b a] at hp hm
    have h1 := hsq a ha
    have h2 := hsq b hb
    rw [abs_le]
    constructor <;> linarith
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hu := unit (‖h‖⁻¹ • h) (‖k‖⁻¹ • k) (by simp [norm_smul, hhn.ne'])
    (by simp [norm_smul, hkn.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm] at hu
  rw [inv_mul_le_iff₀ hkn, inv_mul_le_iff₀ hhn] at hu
  exact hu.trans_eq (by ring)

theorem second_symm (hf : ContDiff ℝ 2 f) (u h k : E) :
    fderiv ℝ (fderiv ℝ f) u h k = fderiv ℝ (fderiv ℝ f) u k h := by
  have h' : ContDiffAt ℝ 2 f u := ContDiff.contDiffAt hf
  exact (h'.isSymmSndFDerivAt (by simp)).eq h k

end SigmaModel.ConditionalInterpolation
