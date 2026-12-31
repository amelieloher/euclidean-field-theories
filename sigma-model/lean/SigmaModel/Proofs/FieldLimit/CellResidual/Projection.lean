module

public import SigmaModel.Proofs.Mob.Residual.Gradient
public import SigmaModel.Proofs.Mob.Residual.Gap
public import SigmaModel.Defs.Point.Prediction
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-! Projection of an infinite-radius residual for FieldLiftCellResidual, L8019–L8023. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FieldCellResidual

open FormCalc MobResidualProof Bg

variable {ι : Type} [Fintype ι] {n : ℕ}

local instance (ν : Measure (Config ι n)) : CompleteSpace (pointGradientSpan ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Smooth scalar gradients belong to the closed gradient span. -/
theorem gradient_mem_span (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    cls ν (gradArray F) ∈ pointGradientSpan ν := by
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0)
  let a : Smooth ℝ ι n 0 := ⟨e ∘ F, e.toContinuousLinearEquiv.contDiff.comp hF⟩
  have he : a.ext (fun _ => 1) = gradArray F := by
    funext q I
    have hd := (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (ambient q)
      (hF.differentiable (by simp) _).hasFDerivAt).fderiv
    change fderiv ℝ a.toFun (ambient q) = _ at hd
    unfold Smooth.ext
    rw [hd, Fin.sum_univ_one]
    simp [gradArray, e]
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨cls ν a.val, ?_⟩
  rw [← he]
  exact ((SmoothFormClass.proof ℝ ι n 0 a (fun _ => 1)).2.2 ν).2.2

/-- The closed gradient span consists of closed one-forms. -/
theorem span_in_kernel (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (d : FormSp ℝ ν 1)
    (hd : d ∈ pointGradientSpan ν) :
    WithLp.toLp 2 (d, 0) ∈ extGraph ℝ ν (fun _ => 1) 1 := by
  let E := FormSp ℝ ν 1
  let F := FormSp ℝ ν 2
  let A : E →L[ℝ] WithLp 2 (E × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.id ℝ E |>.prod (0 : E →L[ℝ] F))
  let H := (extGraph ℝ ν (fun _ => 1) 1).comap A.toLinearMap
  have hc : IsClosed (H : Set E) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  have hle : pointGradientSpan ν ≤ H := by
    apply Submodule.topologicalClosure_minimal _ _ hc
    apply Submodule.span_le.mpr
    rintro y ⟨f, hf⟩
    exact (Bg.ExtGraphComplex.proof ℝ ι n 0 ν (fun _ => 1)).1 f y hf
  exact hle hd

/-- A projection onto a smaller closed subspace contracts the error from a larger one. -/
theorem projection_residual_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P K : Submodule ℝ E) [P.HasOrthogonalProjection] [K.HasOrthogonalProjection]
    (hPK : P ≤ K) (U W : E) (hW : W ∈ P) :
    ‖P.starProjection U - W‖ ≤ ‖K.starProjection U - W‖ := by
  have he : P.starProjection U = P.starProjection (K.starProjection U) := by
    rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro V hV
    exact K.starProjection_inner_eq_zero U V (hPK hV)
  calc
    ‖P.starProjection U - W‖ = ‖P.starProjection (K.starProjection U - W)‖ := by
      rw [map_sub, P.starProjection_eq_self_iff.mpr hW, he]
    _ ≤ _ := P.norm_starProjection_apply_le _

/-- Projecting the zero-penalty residual onto the gradient span reduces its error. -/
theorem residual_projection_le {R : ℕ} (hn : 0 < n) (β : ℝ) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : FormSp ℝ (condLaw β Q η) 1) (hW : W ∈ pointGradientSpan (condLaw β Q η)) :
    ‖pointProjection β Q (rotArr (fun _ => (1 : ℝ)) (fun _ => A)) η - W‖ ≤
      ‖(mobResidualPair β Q η A none).fst - W‖ := by
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  let G := extGraph ℝ ν (fun _ => 1) 1
  let K := (Gᗮ.map (WithLp.fstL 2 ℝ _ _).toLinearMap)ᗮ
  let : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hPK : pointGradientSpan ν ≤ K := fun v hv =>
    (horizontal_mem G v).mpr (span_in_kernel ν v hv)
  exact projection_residual_le (pointGradientSpan ν) K hPK _ W hW

end SigmaModel.FieldCellResidual
