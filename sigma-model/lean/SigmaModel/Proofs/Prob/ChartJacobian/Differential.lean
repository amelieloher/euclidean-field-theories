module

public import SigmaModel.Statements.Prob.Sphere
public import SigmaModel.Proofs.Spin.Output.Graph
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Differentials of the product graph chart for ProbSphereChartJacobian (P2:L1840–1845).
-/

public section

namespace SigmaModel.ProbChart

open Bg Filter ContinuousLinearMap

noncomputable section

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Product graph on the chosen tangent frames. -/
@[expose] def chart (a : Config I n) (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i))
    (z : I → Amb (n-1)) : I → Amb n :=
  fun i => spinGraphChart (a i) (e i (z i))

/-- Product coordinate projection. -/
@[expose] def coords (a : Config I n) (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) :
    (I → Amb n) →L[ℝ] I → Amb (n-1) :=
  ContinuousLinearMap.pi fun i =>
    (e i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((SpinTangent (a i)).orthogonalProjectionOnto.comp (ContinuousLinearMap.proj i))

omit [Fintype I] in
theorem coords_apply (a : Config I n) (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i))
    (v : I → Amb n) (i : I) :
    coords a e v i = (e i).symm ((SpinTangent (a i)).orthogonalProjectionOnto (v i)) := rfl

omit [Fintype I] in
theorem coords_chart (a : Config I n) (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i))
    (z : I → Amb (n-1)) : coords a e (chart a e z) = z := by
  funext i
  rw [coords_apply]
  simp [chart, spinGraphChart, map_add, map_smul,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem chart_differentiableAt (a : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) (z : I → Amb (n-1))
    (hz : ∀ i, ‖z i‖ < 1) : DifferentiableAt ℝ (chart a e) z := by
  apply differentiableAt_pi.mpr
  intro i
  let P : (I → Amb (n-1)) →L[ℝ] Amb (n-1) := ContinuousLinearMap.proj i
  have hi : DifferentiableAt ℝ (fun w : I → Amb (n-1) => e i (w i)) z := by
    exact ((e i).toContinuousLinearEquiv.toContinuousLinearMap.comp P).differentiableAt
  have hp : 0 < 1 - ‖e i (z i)‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
    nlinarith [hz i, norm_nonneg (z i)]
  have hsub : DifferentiableAt ℝ (fun w : I → Amb (n-1) => 1 - ‖e i (w i)‖ ^ 2) z :=
    (differentiableAt_const (𝕜 := ℝ) (x := z) (1 : ℝ)).sub (hi.norm_sq (𝕜 := ℝ))
  have hs := hsub.sqrt hp.ne'
  exact (hs.smul (differentiableAt_const (𝕜 := ℝ) (x := z) (a i : Amb n))).add
    (((SpinTangent (a i)).subtypeL.differentiableAt).comp z hi)

theorem chart_near_unit (a : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) (z : I → Amb (n-1))
    (hz : ∀ i, ‖z i‖ < 1) : ∀ᶠ w in nhds z, ∀ i, ‖chart a e w i‖ = 1 := by
  have h : ∀ᶠ w in nhds z, ∀ i, ‖w i‖ < 1 := Filter.eventually_all.mpr fun i =>
    (continuous_apply i).norm.continuousAt.eventually_lt continuousAt_const (hz i)
  filter_upwards [h] with w hw i
  exact SpinOutput.norm_graph (a i) _ (by simpa using (hw i).le)

/-- The derivative of a map whose values locally lie on unit spheres is tangent. -/
theorem tangent_of_near_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → I → Amb n) (x : E) (L : E →L[ℝ] I → Amb n)
    (hd : HasFDerivAt f L x) (hu : ∀ᶠ y in nhds x, ∀ i, ‖f y i‖ = 1)
    (v : E) (i : I) : inner ℝ (f x i) (L v i) = 0 := by
  have h := ((ContinuousLinearMap.proj i).hasFDerivAt.comp x hd).norm_sq
  have he : (fun _ : E => (1 : ℝ)) =ᶠ[nhds x] fun y => ‖f y i‖ ^ 2 := by
    filter_upwards [hu] with y hy
    simp [hy i]
  have he' := (h.congr_of_eventuallyEq he).unique (hasFDerivAt_const 1 x)
  have hh := congrArg (fun M : E →L[ℝ] ℝ => M v) he'
  simp only [two_smul, add_apply, comp_apply, proj_apply, innerSL_apply_apply, zero_apply,
    Function.comp_apply] at hh
  linarith

theorem chart_deriv_coords (a : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) (z : I → Amb (n-1))
    (hz : ∀ i, ‖z i‖ < 1) :
    (coords a e).comp (fderiv ℝ (chart a e) z) = ContinuousLinearMap.id ℝ _ := by
  have h := (coords a e).hasFDerivAt.comp z
    (chart_differentiableAt a e z hz).hasFDerivAt
  have he : (⇑(coords a e) ∘ chart a e) = id := funext (coords_chart a e)
  rw [he] at h
  exact h.unique (hasFDerivAt_id z)

end

end SigmaModel.ProbChart
