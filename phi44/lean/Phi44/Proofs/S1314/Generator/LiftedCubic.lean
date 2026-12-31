module

public import Phi44.Proofs.S1314.Generator.ImplicitPath
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A cubic vector field induces a smooth map on continuous paths over a compact time interval. -/

noncomputable section

open Set
open scoped ContDiff

namespace Phi44.Proofs.Generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type*} [Fintype I]

/-- A linear vector field perturbed by a sum of scalar cubes in fixed directions. -/
@[expose] public def cubicDrift (L : E →L[ℝ] E) (p : I → E →L[ℝ] ℝ) (v : I → E) (u : E) : E :=
  L u + ∑ i, p i u ^ 3 • v i

section Lift

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

/-- The pointwise lift of a cubic vector field to continuous paths. -/
@[expose] public def liftCubicDrift (L : E →L[ℝ] E) (p : I → E →L[ℝ] ℝ) (v : I → E)
    (u : C(T, E)) : C(T, E) :=
  L.compLeftContinuous ℝ T u +
    ∑ i, ((ContinuousLinearMap.id ℝ ℝ).smulRight (v i)).compLeftContinuous ℝ T
      (((p i).compLeftContinuous ℝ T u) ^ 3)

omit [CompactSpace T] in
public theorem liftCubicDrift_apply (L : E →L[ℝ] E) (p : I → E →L[ℝ] ℝ) (v : I → E)
    (u : C(T, E)) (t : T) : liftCubicDrift L p v u t = cubicDrift L p v (u t) := by
  unfold liftCubicDrift cubicDrift
  rw [ContinuousMap.add_apply, ContinuousMap.sum_apply]
  rfl

public theorem cubicDrift_smooth (L : E →L[ℝ] E) (p : I → E →L[ℝ] ℝ) (v : I → E) :
    ContDiff ℝ ∞ (cubicDrift L p v) := by
  unfold cubicDrift
  exact L.contDiff.add (ContDiff.sum fun i _ =>
    ((p i).contDiff.pow 3).smul contDiff_const)

public theorem liftCubicDrift_smooth (L : E →L[ℝ] E) (p : I → E →L[ℝ] ℝ) (v : I → E) :
    ContDiff ℝ ∞ (liftCubicDrift (T := T) L p v) := by
  unfold liftCubicDrift
  exact (L.compLeftContinuous ℝ T).contDiff.add (ContDiff.sum fun i _ =>
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (v i)).compLeftContinuous ℝ T).contDiff.comp
      (((p i).compLeftContinuous ℝ T).contDiff.pow 3))

/-- The derivative on path space acts pointwise by the derivative of the cubic vector field. -/
public theorem fderiv_liftCubicDrift (L : E →L[ℝ] E) (p : I → E →L[ℝ] ℝ) (v : I → E)
    (u w : C(T, E)) (t : T) :
    fderiv ℝ (liftCubicDrift L p v) u w t = fderiv ℝ (cubicDrift L p v) (u t) (w t) := by
  let e := ContinuousMap.evalCLM (R := ℝ) (M := E) t
  have he : e ∘ liftCubicDrift L p v = cubicDrift L p v ∘ e :=
    funext fun a => liftCubicDrift_apply L p v a t
  have h₁ := e.hasFDerivAt.comp u
    (((liftCubicDrift_smooth (T := T) L p v).differentiable (by simp) u).hasFDerivAt)
  have h₂ := (((cubicDrift_smooth L p v).differentiable (by simp) (u t)).hasFDerivAt).comp u
    e.hasFDerivAt
  have hh := h₁.fderiv.symm.trans ((congrArg (fun f => fderiv ℝ f u) he).trans h₂.fderiv)
  exact congrArg (fun (l : C(T, E) →L[ℝ] E) => l w) hh

end Lift

variable [CompleteSpace E] {T : ℝ}

/-- The path-valued solution of a forced cubic ODE depends smoothly on its initial value. -/
public theorem cubic_integral_ode_smooth (hT : 0 ≤ T)
    (L : E →L[ℝ] E) (p : I → E →L[ℝ] ℝ) (v : I → E)
    (W : C(Icc (0 : ℝ) T, E)) (Y : E → C(Icc (0 : ℝ) T, E)) (hY : Continuous Y)
    (he : ∀ x (s : Icc (0 : ℝ) T), Y x s = x + W s +
      ∫ r in (0 : ℝ)..(s : ℝ), cubicDrift L p v (Y x (projIcc 0 T hT r))) :
    ContDiff ℝ ∞ Y := by
  let B := liftCubicDrift (T := Icc (0 : ℝ) T) L p v
  let A (u : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, E →L[ℝ] E) :=
    ⟨fun s => fderiv ℝ (cubicDrift L p v) (u s),
      ((cubicDrift_smooth L p v).continuous_fderiv (by simp)).comp u.continuous⟩
  apply contDiff_integral_ode hT B (liftCubicDrift_smooth L p v) A
    (fderiv_liftCubicDrift L p v) W Y hY
  intro x s
  simpa only [B, liftCubicDrift_apply] using he x s

end Phi44.Proofs.Generator
