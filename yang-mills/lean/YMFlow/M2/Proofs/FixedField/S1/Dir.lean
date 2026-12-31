module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Torus
public import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Taylor.RQ2

/-!
# l.fixedfield, Step 1: `dirDeriv` of a smooth function is its iterated derivative
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.Taylor (iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {L : ℕ+}

theorem iter_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → ℝ} {x : E} {j : ℕ} (hf : ContDiffAt ℝ j f x) (g : F →L[ℝ] E) :
    iteratedFDeriv ℝ j (fun t => f (x + g t)) 0 =
      (iteratedFDeriv ℝ j f x).compContinuousLinearMap fun _ => g := by
  have h0 : ContDiffAt ℝ j (fun y => f (x + y)) (g 0) := by
    rw [map_zero]
    have hf' : ContDiffAt ℝ j f (x + 0) := by rwa [add_zero]
    exact hf'.comp (0 : E) (contDiffAt_const.add contDiffAt_id)
  have h := iteratedFDeriv_comp_clm_at (f := fun y => f (x + y)) g h0 le_rfl
  rw [map_zero, iteratedFDeriv_comp_add_left, add_zero] at h
  exact h

theorem dirDeriv_eq_iter {k : ℕ} {F : Field (Torus L) (Lie N) → ℝ} {A : Field (Torus L) (Lie N)}
    (hF : ContDiffAt ℝ k F A) (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N) :
    dirDeriv F A es Xs = iteratedFDeriv ℝ k F A (fun i => atLink (es i) (Xs i)) := by
  unfold dirDeriv
  have h : (fun t : Fin k → ℝ => F (A + ∑ i, t i • atLink (es i) (Xs i))) =
      fun t => F (A + Lib.Taylor.dirLin es Xs t) := by
    funext t; rw [Lib.Taylor.dirLin_apply]
  rw [h, iter_affine hF, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  rw [Lib.Taylor.dirLin_apply]
  simp [Pi.single_apply]

end YMFlow.M2.Proofs.FixedField.S1
