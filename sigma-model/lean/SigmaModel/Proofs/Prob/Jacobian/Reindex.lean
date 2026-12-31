module

public import SigmaModel.Statements.Prob.Sphere
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# ProbSphereJacobianReindex (P2:L1839–1845)


-/

public section

namespace SigmaModel

theorem ProbSphereJacobianReindex.proof : ProbSphereJacobianReindex.Stmt := by
  intro I J _ _ n e T F q hd
  let E : (J → Amb n) ≃L[ℝ] (I → Amb n) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : I => Amb n) e.symm
  have hE : ∀ v, E v = v ∘ e := fun v => by
    funext i
    have h := Equiv.piCongrLeft_apply_apply (fun _ : I => Amb n) e.symm v (e i)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hE' : ∀ v, E.symm v = v ∘ e.symm := fun v => by
    rw [ContinuousLinearEquiv.symm_apply_eq, hE]; funext i; simp [Function.comp_def]
  have hF : (fun v : J → Amb n => F (v ∘ e) ∘ e.symm) = E.symm ∘ F ∘ E := by
    funext v; simp only [Function.comp_apply, hE, hE']
  have hq : E (Bg.ambientConfig q) = Bg.ambientConfig (q ∘ e) := by rw [hE]; rfl
  have hf : fderiv ℝ (fun v : J → Amb n => F (v ∘ e) ∘ e.symm) (Bg.ambientConfig q) =
      (E.symm : (I → Amb n) →L[ℝ] (J → Amb n)).comp
        ((fderiv ℝ F (Bg.ambientConfig (q ∘ e))).comp
          (E : (J → Amb n) →L[ℝ] (I → Amb n))) := by
    rw [hF]
    have h1 : HasFDerivAt F (fderiv ℝ F (Bg.ambientConfig (q ∘ e))) (E (Bg.ambientConfig q)) := by
      rw [hq]; exact hd.hasFDerivAt
    exact (E.symm.hasFDerivAt.comp _ (h1.comp _ E.hasFDerivAt)).fderiv
  have key : ∀ (A : (J → Amb n) →ₗ[ℝ] (J → Amb n)) (B : (I → Amb n) →ₗ[ℝ] (I → Amb n)),
      (∀ v, E (A v) = B (E v)) → |LinearMap.det A| = |LinearMap.det B| := by
    intro A B h
    rw [← LinearMap.det_conj A E.toLinearEquiv]
    congr 2
    apply LinearMap.ext
    intro v
    have := h (E.symm v)
    rw [E.apply_symm_apply] at this
    exact this
  unfold probSphereJacobian probExtendedJacobian
  rw [hf]
  apply key
  intro v
  change E (E.symm (fderiv ℝ F _ (E fun j => Bg.spinProj (Bg.ambientConfig q j) (v j))) + _) = _
  rw [map_add, E.apply_symm_apply]
  simp only [hE]
  funext i
  have h : T (q ∘ e) (e.symm (e i)) = T (q ∘ e) i := by rw [e.symm_apply_apply]
  change _ + inner ℝ (q (e i) : Amb n) (v (e i)) • (T (q ∘ e) (e.symm (e i)) : Amb n) = _
  rw [h]
  rfl

end SigmaModel
