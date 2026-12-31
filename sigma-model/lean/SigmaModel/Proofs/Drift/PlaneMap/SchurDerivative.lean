module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The quadratic part of `DriftPlaneMap` is the Schur Hessian (L2250 and L2267). -/

public section

namespace SigmaModel.DriftPlaneMap

private theorem iterated_inner {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (L M : E →L[ℝ] V) (w : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun x => inner ℝ (L x) (M x)) 0 w =
      inner ℝ (L (w 0)) (M (w 1)) + inner ℝ (L (w 1)) (M (w 0)) := by
  let f (x : E) := inner ℝ (L x) (M x)
  let eval := ContinuousLinearMap.apply ℝ ℝ (w 1)
  have hf : ContDiff ℝ 2 f := L.contDiff.inner ℝ M.contDiff
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (0 : E) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable_one.differentiableAt
  have he : fderiv ℝ (⇑eval ∘ fderiv ℝ f) 0 =
      eval.comp (fderiv ℝ (fderiv ℝ f) 0) := by
    exact (eval.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  rw [iteratedFDeriv_two_apply]
  change (eval.comp (fderiv ℝ (fderiv ℝ f) 0)) (w 0) = _
  rw [← he]
  let N : E →L[ℝ] ℝ :=
    (innerSL ℝ (M (w 1))).comp L + (innerSL ℝ (L (w 1))).comp M
  have heq : (⇑eval ∘ fderiv ℝ f) = N := by
    funext x
    change fderiv ℝ (fun z => inner ℝ (L z) (M z)) x (w 1) = _
    rw [fderiv_inner_apply ℝ L.differentiableAt M.differentiableAt, L.fderiv, M.fderiv]
    simp only [N, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, real_inner_comm (L x)]
  rw [heq, N.fderiv]
  simp only [N, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_comm (M (w 1))]

theorem quadratic_derivative {d : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (S : Y → Y → ℝ) (I : Fin 2 → Y) (w : Fin 2 → Amb d) :
    driftDerivative (fun v => (∑ x, ∑ y, S x y * inner ℝ (v x) (v y)) / 2) I w =
      ((S (I 0) (I 1) + S (I 1) (I 0)) / 2) * inner ℝ (w 0) (w 1) := by
  let p (x : Y) : (Y → Amb d) →L[ℝ] Amb d := ContinuousLinearMap.proj x
  let f (x y : Y) (v : Y → Amb d) := (S x y / 2) * inner ℝ (v x) (v y)
  have hf (x y : Y) : ContDiff ℝ 2 (f x y) :=
    ((p x).contDiff.inner ℝ (p y).contDiff).const_smul (S x y / 2)
  have hfun : (fun v : Y → Amb d => (∑ x, ∑ y, S x y * inner ℝ (v x) (v y)) / 2) =
      fun v => ∑ x, ∑ y, f x y v := by
    funext v
    simp only [f, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hsum (x : Y) : ContDiffAt ℝ 2 (fun v => ∑ y, f x y v) 0 :=
    ContDiffAt.sum fun y _ => (hf x y).contDiffAt
  have hderiv (x y : Y) (z : Fin 2 → Y → Amb d) :
      iteratedFDeriv ℝ 2 (f x y) 0 z = (S x y / 2) *
        (inner ℝ (z 0 x) (z 1 y) + inner ℝ (z 1 x) (z 0 y)) := by
    change iteratedFDeriv ℝ 2 ((S x y / 2) •
      (fun v => inner ℝ (p x v) (p y v))) 0 z = _
    rw [iteratedFDeriv_const_smul_apply
      ((p x).contDiff.inner ℝ (p y).contDiff).contDiffAt]
    simpa only [smul_apply, smul_eq_mul, p, ContinuousLinearMap.proj_apply] using
      congrArg (fun a : ℝ => (S x y / 2) * a) (iterated_inner (p x) (p y) z)
  have hsum' (x : Y) : iteratedFDeriv ℝ 2 (fun v => ∑ y, f x y v) 0 =
      ∑ y, iteratedFDeriv ℝ 2 (f x y) 0 :=
    iteratedFDeriv_fun_sum_apply (fun y _ => (hf x y).contDiffAt)
  let z : Fin 2 → Y → Amb d := fun a => Pi.single (I a) (w a)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Y → Amb d) ℝ →+ ℝ :=
    ContinuousMultilinearMap.applyAddHom z
  rw [hfun, driftDerivative, iteratedFDeriv_fun_sum_apply (fun x _ => hsum x)]
  change ev (∑ x, iteratedFDeriv ℝ 2 (fun v => ∑ y, f x y v) 0) = _
  simp only [hsum', map_sum]
  change (∑ x, ∑ y, iteratedFDeriv ℝ 2 (f x y) 0 z) = _
  simp only [hderiv, mul_add, Finset.sum_add_distrib]
  simp [z, Pi.single_apply, apply_ite, real_inner_comm (w 1)]
  rw [Finset.sum_eq_single (I 1)]
  · simp only [ite_true]
    ring
  · intro x _ hx
    simp [hx]
  · simp

end SigmaModel.DriftPlaneMap


