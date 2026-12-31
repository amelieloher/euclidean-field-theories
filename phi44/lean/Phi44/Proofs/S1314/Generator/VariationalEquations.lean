module

public import Phi44.Proofs.S1314.Generator.Volterra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! First and second variations of the forced integral equation in the box. -/

noncomputable section

open Set
open scoped ContDiff

namespace Phi44.Proofs.Generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} (hT : 0 ≤ T)


omit [CompleteSpace E] in
private theorem variation_linear {B : (C(Icc (0 : ℝ) T, E)) → (C(Icc (0 : ℝ) T, E))} {Y : E → (C(Icc (0 : ℝ) T, E))}
    (hB : ContDiff ℝ ∞ B) (hY : ContDiff ℝ ∞ Y) (W : (C(Icc (0 : ℝ) T, E)))
    (J : (C(Icc (0 : ℝ) T, E)) →L[ℝ] (C(Icc (0 : ℝ) T, E)))
    (he : ∀ x, Y x = ContinuousMap.const (Icc (0 : ℝ) T) x + W + J (B (Y x)))
    (x u : E) :
    fderiv ℝ Y x u = ContinuousMap.const (Icc (0 : ℝ) T) u +
      J (fderiv ℝ B (Y x) (fderiv ℝ Y x u)) := by
  let c := ContinuousLinearMap.const (R := ℝ) (M := E) (Icc (0 : ℝ) T)
  have hd := (c.hasFDerivAt.add_const W).add (J.hasFDerivAt.comp x
    (((hB.differentiable (by simp) _).hasFDerivAt).comp x
      (hY.differentiable (by simp) x).hasFDerivAt))
  change HasFDerivAt (fun x => ContinuousMap.const (Icc (0 : ℝ) T) x + W + J (B (Y x))) _ x at hd
  rw [← funext he] at hd
  exact congrArg (fun (l : E →L[ℝ] C(Icc (0 : ℝ) T, E)) => l u) hd.fderiv

/-- The first variation starts at the perturbation and solves the linearized equation. -/
public theorem first_variation_integral {B : (C(Icc (0 : ℝ) T, E)) → (C(Icc (0 : ℝ) T, E))} {b : E → E} {Y : E → (C(Icc (0 : ℝ) T, E))}
    (hB : ContDiff ℝ ∞ B) (hY : ContDiff ℝ ∞ Y) (W : (C(Icc (0 : ℝ) T, E)))
    (hB₁ : ∀ p q t, fderiv ℝ B p q t = fderiv ℝ b (p t) (q t))
    (he : ∀ x (s : (Icc (0 : ℝ) T)), Y x s = x + W s +
      ∫ r in (0 : ℝ)..(s : ℝ), B (Y x) (projIcc 0 T hT r))
    (x u : E) (s : (Icc (0 : ℝ) T)) :
    fderiv ℝ Y x u s = u + ∫ r in (0 : ℝ)..(s : ℝ),
      fderiv ℝ b (Y x (projIcc 0 T hT r)) (fderiv ℝ Y x u (projIcc 0 T hT r)) := by
  let J := volterraOperator hT (ContinuousMap.const (Icc (0 : ℝ) T) (ContinuousLinearMap.id ℝ E))
  have he' (x : E) : Y x = ContinuousMap.const (Icc (0 : ℝ) T) x + W + J (B (Y x)) := by
    ext t
    change Y x t = x + W t + J (B (Y x)) t
    simpa only [J, volterraOperator_apply, ContinuousMap.const_apply, ContinuousLinearMap.id_apply] using he x t
  have h := congrArg (fun p : (C(Icc (0 : ℝ) T, E)) => p s) (variation_linear hB hY W J he' x u)
  change fderiv ℝ Y x u s = u + J (fderiv ℝ B (Y x) (fderiv ℝ Y x u)) s at h
  simpa only [J, volterraOperator_apply, ContinuousMap.const_apply, ContinuousLinearMap.id_apply, hB₁] using h

/-- The mixed second variation has zero initial value. Its source is the second
derivative of the drift applied to the two first variations. -/
public theorem second_variation_integral {B : (C(Icc (0 : ℝ) T, E)) → (C(Icc (0 : ℝ) T, E))} {b : E → E} {Y : E → (C(Icc (0 : ℝ) T, E))}
    (hB : ContDiff ℝ ∞ B) (hb : ContDiff ℝ ∞ b) (hY : ContDiff ℝ ∞ Y) (W : (C(Icc (0 : ℝ) T, E)))
    (hB₁ : ∀ p q t, fderiv ℝ B p q t = fderiv ℝ b (p t) (q t))
    (he : ∀ x (s : (Icc (0 : ℝ) T)), Y x s = x + W s +
      ∫ r in (0 : ℝ)..(s : ℝ), B (Y x) (projIcc 0 T hT r))
    (x u v : E) (s : (Icc (0 : ℝ) T)) :
    fderiv ℝ (fun y => fderiv ℝ Y y u) x v s =
      ∫ r in (0 : ℝ)..(s : ℝ),
        (fderiv ℝ (fderiv ℝ b) (Y x (projIcc 0 T hT r))
          (fderiv ℝ Y x v (projIcc 0 T hT r)))
          (fderiv ℝ Y x u (projIcc 0 T hT r)) +
        fderiv ℝ b (Y x (projIcc 0 T hT r))
          (fderiv ℝ (fun y => fderiv ℝ Y y u) x v (projIcc 0 T hT r)) := by
  let J := volterraOperator hT (ContinuousMap.const (Icc (0 : ℝ) T) (ContinuousLinearMap.id ℝ E))
  have he' (x : E) : Y x = ContinuousMap.const (Icc (0 : ℝ) T) x + W + J (B (Y x)) := by
    ext t
    change Y x t = x + W t + J (B (Y x)) t
    simpa only [J, volterraOperator_apply, ContinuousMap.const_apply, ContinuousLinearMap.id_apply] using he x t
  let A (y : E) := fderiv ℝ Y y u
  let U (y : E) := fderiv ℝ B (Y y) (A y)
  have hA : ContDiff ℝ ∞ A :=
    (hY.fderiv_right (by simp)).clm_apply contDiff_const
  have hD : HasFDerivAt U (fderiv ℝ U x) x := by
    apply DifferentiableAt.hasFDerivAt
    exact (((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).comp x
      (hY.differentiable (by simp) x)).clm_apply (hA.differentiable (by simp) x)
  have hV : HasFDerivAt A (J.comp (fderiv ℝ U x)) x := by
    have H := (J.hasFDerivAt.comp x hD).const_add (ContinuousMap.const (Icc (0 : ℝ) T) u)
    exact H.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (variation_linear hB hY W J he' y u))
  have hU (t : (Icc (0 : ℝ) T)) :
      fderiv ℝ U x v t =
        (fderiv ℝ (fderiv ℝ b) (Y x t) (fderiv ℝ Y x v t)) (A x t) +
        fderiv ℝ b (Y x t) (fderiv ℝ A x v t) := by
    let e := ContinuousMap.evalCLM (R := ℝ) (M := E) t
    have h₁ := e.hasFDerivAt.comp x hD
    have hYₜ := e.hasFDerivAt.comp x (hY.differentiable (by simp) x).hasFDerivAt
    have hAₜ := e.hasFDerivAt.comp x (hA.differentiable (by simp) x).hasFDerivAt
    have hf := ((hb.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (Y x t)).hasFDerivAt
    have h₂ := (hf.comp x hYₜ).clm_apply hAₜ
    have hh := h₁.fderiv.symm.trans ((congrArg (fun f => fderiv ℝ f x)
      (funext fun y => hB₁ (Y y) (A y) t)).trans h₂.fderiv)
    simpa only [e, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Function.comp_apply, ContinuousMap.evalCLM_apply,
      add_comm] using congrArg (fun (l : E →L[ℝ] E) => l v) hh
  have h := congrArg (fun (l : E →L[ℝ] (C(Icc (0 : ℝ) T, E))) => l v s) hV.fderiv
  change fderiv ℝ A x v s = J (fderiv ℝ U x v) s at h
  simpa only [J, volterraOperator_apply, ContinuousMap.const_apply, ContinuousLinearMap.id_apply, hU] using h

end Phi44.Proofs.Generator
