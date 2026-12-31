module

public import SigmaModel.Statements.Bg.Forms.Complex
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
# Smooth forms and their classes

Proof of `Bg.SmoothFormClass`, using the tangent projection at L213–L215, the
smooth graph at L224–L231, and the weighted exterior derivative at L5735.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

namespace FormClasses

/-- The coordinate expansion in the ambient Euclidean space at a site. -/
theorem sum_smul_basisVec {n : ℕ} (v : Amb n) :
    ∑ i, v i • basisVec i = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basisVec] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

/-- Pairing with the ambient coordinate vector gives its coordinate. -/
theorem inner_basisVec {n : ℕ} (v : Amb n) (i : Fin n) :
    ⟪v, basisVec i⟫_ℝ = v i := by
  simp [basisVec, EuclideanSpace.inner_single_right]

end FormClasses

namespace SmoothFormClass

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}

omit [Fintype ι] in
private theorem sum_radial_frame (q : Config ι n) (x : ι) :
    ∑ i, (q x : Amb n) i • frame q (x, i) = 0 := by
  classical
  let v : Amb n := q x
  let T : Amb n →L[ℝ] Amb n :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ v).smulRight v
  have hnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (q x).property
  let L : Amb n →ₗ[ℝ] (ι → Amb n) :=
    (LinearMap.single ℝ (fun _ : ι => Amb n) x).comp T.toLinearMap
  have hL (i : Fin n) : L (basisVec i) = frame q (x, i) := rfl
  simp_rw [← hL, ← map_smul, ← map_sum, FormClasses.sum_smul_basisVec]
  have hT : T v = 0 := by
    simp [T, innerSL_apply_apply, hnorm]
  change Pi.single (M := fun _ : ι => Amb n) x (T v) = 0
  rw [hT, Pi.single_zero]

private theorem val_in_fibre (a : Smooth 𝕜 ι n p) (q : Config ι n) :
    arr (a.val q) ∈ fibre 𝕜 q p := by
  classical
  let A := (a.toFun (ambient q)).toAlternatingMap
  let c : 𝕜 := ((Real.sqrt (p.factorial : ℝ))⁻¹ : ℝ)
  refine ⟨fun I k l hkl => ?_, fun I k x => ?_⟩
  · change c * A ((frame q ∘ I) ∘ Equiv.swap k l) = -(c * A (frame q ∘ I))
    rw [A.map_swap _ hkl, mul_neg]
  · have hupdate (i : Fin n) :
        frame q ∘ Function.update I k (x, i) =
          Function.update (frame q ∘ I) k (frame q (x, i)) := by
      funext l
      by_cases hl : l = k
      · subst l
        simp
      · simp [Function.update_of_ne hl]
    change ∑ i, (((q x : Amb n) i : ℝ) : 𝕜) *
      (c * A (frame q ∘ Function.update I k (x, i))) = 0
    simp_rw [hupdate, mul_left_comm _ c, ← RCLike.real_smul_eq_coe_mul,
      ← A.map_update_smul, ← Finset.mul_sum, ← A.map_update_sum, sum_radial_frame]
    rw [show A (Function.update (frame q ∘ I) k 0) = 0 from
      A.toMultilinearMap.map_update_zero _ _, mul_zero]

omit [Fintype ι] in
private theorem continuous_frame (b : ι × Fin n) :
    Continuous fun q : Config ι n => frame q b := by
  classical
  have hx : Continuous fun q : Config ι n => (q b.1 : Amb n) :=
    continuous_subtype_val.comp (continuous_apply b.1)
  have ht : Continuous fun q : Config ι n => tang (q b.1 : Amb n) (basisVec b.2) :=
    continuous_const.sub ((hx.inner (𝕜 := ℝ) continuous_const).smul hx)
  apply continuous_pi
  intro x
  by_cases h : x = b.1
  · simpa [frame, ambFrame, ambient, h] using ht
  · simp [frame, ambFrame, Pi.single_eq_of_ne h, continuous_const]

private theorem continuous_val (a : Smooth 𝕜 ι n p) : Continuous a.val := by
  have ha : Continuous fun q : Config ι n => a.toFun (ambient q) :=
    a.smooth.continuous.comp (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply x))
  apply continuous_pi
  intro I
  exact (ContinuousAlternatingMap.continuous_toContinuousMultilinearMap.comp ha).eval
    (continuous_pi fun k => continuous_frame (I k))

private theorem val_is_class {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι]
    (a : Smooth 𝕜 ι n p) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] : IsClass (cls ν a.val) a.val := by
  have h : Continuous fun q => arr (a.val q) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I =>
      continuous_const.mul ((continuous_apply I).comp (continuous_val a)))
  exact (FieldClass.proof 𝕜 ι n p ν).1 a.val
    (h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (.of_forall (val_in_fibre a))

theorem proof : SmoothFormClass.Stmt := by
  intro 𝕜 _ ι _ n p a w
  refine ⟨val_in_fibre a, continuous_val a, fun ν _ => ?_⟩
  have h := val_is_class a ν
  have hd : IsClass (cls ν (a.ext w)) (a.ext w) := a.val_d w ▸ val_is_class (a.d w) ν
  exact ⟨h, hd, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, h, hd⟩)⟩

end SmoothFormClass
end SigmaModel.Bg
