module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Differentiating an anchored expansion (L4028–L4035)

An additive output-only potential cancels from the source when the output
velocity is independent of the fine coordinates.
-/

public section

namespace SigmaModel.LiftSource

open ContinuousLinearMap LiftFlatScore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiation of a pointwise jet consumes one order. -/
theorem jetAt_fderiv {r : ℕ} {f : E → ℝ} {x : E} {B : ℝ}
    (hf : JetAt (r + 1) f x B) : JetAt r (fderiv ℝ f) x B := by
  constructor
  · exact hf.smooth.fderiv_right_succ
  · intro j hj
    rw [norm_iteratedFDeriv_fderiv]
    exact hf.norm_le _ (Nat.succ_le_succ hj)

/-- A differential applied to a variable velocity retains the product of their
jet bounds. -/
theorem jetAt_directional {r : ℕ} {f : E → ℝ} {v : E → E} {x : E} {B C : ℝ}
    (hf : JetAt (r + 1) f x B) (hv : JetAt r v x C) :
    JetAt r (fun y => fderiv ℝ f y (v y)) x (2 ^ r * B * C) := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.id ℝ _
  have hL : ‖L‖ ≤ 1 := norm_id_le
  refine ((jetAt_fderiv hf).bilinear hv L).mono ?_
  calc
    _ = ‖L‖ * (2 ^ r * B * C) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity [hf.nonneg, hv.nonneg]) hL

/-- Projection of a velocity to the output coordinates is the same at the point
and its anchored point. This cancels the derivative of every output-only term. -/
theorem anchored_deriv_identity
    (a : E →L[ℝ] E) (ha : ∀ x, a (a x) = a x)
    (f : E → ℝ) (v : E → E) (x : E)
    (hf : DifferentiableAt ℝ f x) (hfa : DifferentiableAt ℝ f (a x))
    (hv : a (v x) = a (v (a x))) :
    let R := fun y => f y - f (a y)
    fderiv ℝ f x (v x) - fderiv ℝ f (a x) (v (a x)) =
      fderiv ℝ R x (v x) - fderiv ℝ R (a x) (v (a x)) := by
  intro R
  have hx : HasFDerivAt R (fderiv ℝ f x - (fderiv ℝ f (a x)).comp a) x :=
    hf.hasFDerivAt.sub (hfa.hasFDerivAt.comp x a.hasFDerivAt)
  have hfa' : DifferentiableAt ℝ f (a (a x)) := by rw [ha]; exact hfa
  have hy : HasFDerivAt R
      (fderiv ℝ f (a x) - (fderiv ℝ f (a (a x))).comp a) (a x) :=
    hfa.hasFDerivAt.sub (hfa'.hasFDerivAt.comp (a x) a.hasFDerivAt)
  rw [hx.fderiv, hy.fderiv, ha]
  simp only [sub_apply, comp_apply, hv]
  ring

/-- The anchored directional derivative of a small residual costs one derivative
and one velocity factor. -/
theorem anchored_deriv_jet
    (a : E →L[ℝ] E) (ha : ‖a‖ ≤ 1)
    {f : E → ℝ} {v : E → E} {x : E} {B C : ℝ}
    (hf : JetAt 3 f x B) (hfa : JetAt 3 f (a x) B)
    (hv : JetAt 2 v x C) (hva : JetAt 2 v (a x) C) :
    JetAt 2 (fun y => fderiv ℝ f y (v y) - fderiv ℝ f (a y) (v (a y))) x
      (8 * B * C) := by
  have h₁ := jetAt_directional hf hv
  have h₂ := jetAt_directional hfa hva
  have h₂' := JetAt.affine a (0 : E) (by simpa only [zero_add] using h₂)
  have h₂'' := h₂'.mono (show (2 : ℝ) ^ 2 * B * C * max 1 ‖a‖ ^ 2 ≤
      2 ^ 2 * B * C by rw [max_eq_left ha]; ring_nf; exact le_rfl)
  have h := h₁.sub h₂''
  simpa only [zero_add, show (2 : ℝ) ^ 2 * B * C + 2 ^ 2 * B * C = 8 * B * C by ring]
    using h

end SigmaModel.LiftSource
