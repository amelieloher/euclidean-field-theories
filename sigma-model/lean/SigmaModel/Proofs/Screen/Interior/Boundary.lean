module

public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The boundary source for ScreenInterior

A simultaneous rotation leaves the interior bonds invariant. The resulting score has gradient
only on the exterior-bond labels, as used at L6013–L6015.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenInterior

open FormCalc Bg

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private def boundaryScoreMap (β d : ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) : (ι → Amb n) →L[ℝ] ℝ :=
  (-β) • ∑ x, d • (innerSL ℝ (g x)).comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp (ContinuousLinearMap.proj x))

private theorem boundaryScore_eq (β d : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    rotScore β c g (fun _ => d) A = boundaryScoreMap β d g A := by
  funext u
  simp only [rotScore, RCLike.ofReal_real_eq_id, id_eq, sub_self, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_div, zero_add, boundaryScoreMap,
    smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, neg_mul]
  congr 2
  exact Finset.sum_congr rfl fun x _ => by rw [real_inner_comm]; rfl

private theorem boundaryScore_frame (β d : ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : Config ι n) (b : ι × Fin n) (hb : g b.1 = 0) :
    boundaryScoreMap β d g A (frame q b) = 0 := by
  classical
  simp only [boundaryScoreMap, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero, mul_zero]
  intro x _
  by_cases hx : x = b.1
  · simp [hx, hb]
  · simp [frame, ambFrame, Pi.single_eq_of_ne hx]

private def scalarLift : ℝ →L[ℝ] ((ι → Amb n) [⋀^Fin 0]→L[ℝ] ℝ) :=
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0)
  e.toContinuousLinearEquiv.toContinuousLinearMap

private def scalarForm (L : (ι → Amb n) →L[ℝ] ℝ) : Smooth ℝ ι n 0 :=
  ⟨(scalarLift (ι := ι) (n := n)).comp L, ((scalarLift (ι := ι) (n := n)).comp L).contDiff⟩

private theorem scalarForm_ext (L : (ι → Amb n) →L[ℝ] ℝ) (w : ι → ℝ) (q : Config ι n)
    (I : Idx ι n 1) : (scalarForm L).ext w q I = w (I 0).1 * L (frame q (I 0)) := by
  rw [Smooth.ext, Fin.sum_univ_one]
  change (-1 : ℝ) ^ (0 : ℕ) * w (I 0).1 *
      (fderiv ℝ ((scalarLift (ι := ι) (n := n)).comp L) (ambient q) (frame q (I 0))) _ = _
  rw [ContinuousLinearMap.fderiv]
  simp only [pow_zero, one_mul, ContinuousLinearMap.comp_apply]
  rfl

/-- The adjoint applied to the constant rotation is a scalar with boundary-supported derivative. -/
theorem rotation_boundary_graph (hrot : RotationDivergence.Stmt)
    (β d k : ℝ) (hd : d ≠ 0) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    let ν := scoreLaw β c g (fun _ => k)
    let w : ι → ℝ := fun _ => d
    let u := cls ν (rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => A))
    ∀ [IsFiniteMeasure ν], ∃ (f : FormSp ℝ ν 0) (df : FormSp ℝ ν 1),
      GraphAdjoint (extGraph ℝ ν w 0) u f ∧
      WithLp.toLp 2 (f, df) ∈ extGraph ℝ ν w 0 ∧
      ∀ᵐ q ∂ν, ∀ I : Idx ι n 1, g (I 0).1 = 0 → df.val q I = 0 := by
  intro ν w u hν
  let L := boundaryScoreMap β d g A
  let a := scalarForm L
  have hval : a.val = fun q => funArr (rotScore β c g (fun _ => d) A (ambient q)) := by
    rw [boundaryScore_eq]
    rfl
  refine ⟨cls ν a.val, cls ν (a.ext w), ?_, ?_, ?_⟩
  · rw [hval]
    have he := (hrot ℝ ι n β c g (fun _ => k) ∅ (fun _ => d) w A hc contDiff_const
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ hx => hx.elim) (fun _ => hd) hA).2.2
    have hprofile : (fun x => d / w x) = (fun _ : ι => 1) := funext fun _ => div_self hd
    simp only [RCLike.ofReal_real_eq_id, id_eq, hprofile] at he
    exact he
  · exact ((SmoothFormClass.proof ℝ ι n 0 a w).2.2 ν).2.2
  · filter_upwards [((SmoothFormClass.proof ℝ ι n 0 a w).2.2 ν).2.1] with q hq
    intro I hI
    rw [show (cls ν (a.ext w)).val q = arr (a.ext w q) from hq]
    have hz : a.ext w q I = 0 := by
      rw [scalarForm_ext, boundaryScore_frame β d g A q (I 0) hI, mul_zero]
    change _ * a.ext w q I = 0
    rw [hz, mul_zero]

end

end SigmaModel.ScreenInterior
