module

public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
public import SigmaModel.Proofs.Spin.Contraction.ScoreDifferential
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Clipped affine samples of the chart law

L3338–L3343. The derivative of a clipped affine Gaussian sample has an
integrable first-power bound on every compact output neighbourhood.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinContraction

/-- Take the ambient coordinates of one site from the flattened coordinates. -/
noncomputable def siteVector {X : Type} [Fintype X] {n : ℕ} (x : X) :
    (X × Fin n → ℝ) →L[ℝ] Amb n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (x, k))

/-- Projection of the sample at every site, depending smoothly on the ambient pole. -/
noncomputable def tangentSample {X : Type} [Fintype X] {n : ℕ} (e : Amb n) :
    (X × Fin n → ℝ) →L[ℝ] (X → Amb n) :=
  ContinuousLinearMap.pi fun x =>
    (ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ e).smulRight e).comp (siteVector x)

@[simp]
theorem tangentSample_apply {X : Type} [Fintype X] {n : ℕ}
    (e : Amb n) (z : X × Fin n → ℝ) (x : X) :
    tangentSample e z x = Bg.spinProj e (siteVector x z) := by
  simp [tangentSample, Bg.spinProj]

theorem tangentSample_smooth {X : Type} [Fintype X] {n : ℕ} :
    ContDiff ℝ 1 (tangentSample (X := X) (n := n)) := by
  rw [contDiff_clm_apply_iff]
  intro z
  apply contDiff_pi.mpr
  intro x
  simp only [tangentSample_apply, Bg.spinProj]
  exact contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)

noncomputable def clipField {X : Type} {n : ℕ} (R : ℝ) (v : X → Amb n) (x : X) : Amb n :=
  radialClip R (v x)

theorem clipField_smooth {X : Type} [Fintype X] {n : ℕ} {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (clipField (X := X) (n := n) R) :=
  contDiff_pi.mpr fun x => (radialClip_smooth hR 1).comp (contDiff_apply ℝ _ x)

theorem clipField_derivative_bounded {X : Type} [Fintype X] {n : ℕ}
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : X → Amb n, ‖fderiv ℝ (clipField R) v‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := radialClip_derivative_bounded (E := Amb n) hR
  refine ⟨C, hC, fun v => ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg w))).2
  intro x
  have hp := fderiv_apply ((clipField_smooth (X := X) (n := n) hR).differentiable
    (by simp) v) x
  have h₁ : fderiv ℝ (fun q : X → Amb n => clipField R q x) v =
      (fderiv ℝ (radialClip R) (v x)).comp (ContinuousLinearMap.proj x) :=
    by
      unfold clipField
      have h := ((radialClip_smooth (E := Amb n) hR 1).differentiable (by simp)
        (v x)).hasFDerivAt.comp v
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x).hasFDerivAt
      exact h.fderiv
  rw [h₁] at hp
  have he := congrArg (fun P : (X → Amb n) →L[ℝ] Amb n => P w) hp
  change fderiv ℝ (radialClip R) (v x) (w x) = (fderiv ℝ (clipField R) v w) x at he
  rw [← he]
  exact ((fderiv ℝ (radialClip R) (v x)).le_opNorm (w x)).trans
    (mul_le_mul (hc _) (norm_le_pi_norm _ _) (norm_nonneg _) hC)

theorem ambientClipped_eq_clipField {X : Type} [Fintype X] {n : ℕ} (σ : ℝ)
    (e : Amb n) (z : X × Fin n → ℝ) :
    ambientClipped σ (e, z) = clipField (σ ^ 20) (tangentSample e z) := by
  funext x
  rw [clipField, tangentSample_apply]
  unfold ambientClipped siteVector
  rfl

/-- The two components of the chart data have an affine derivative envelope. -/
theorem clipped_affine_data_bound {V X Y : Type*} {I : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype I]
    {n : ℕ} {R : ℝ} (hR : 0 < R) {U : Set V} (hU : IsOpen U)
    (q : V → Y) (A : V → X →L[ℝ] (I → Amb n)) (d : V → I → Amb n)
    (hq : ContDiffOn ℝ 1 q U) (hA : ContDiffOn ℝ 1 A U) (hd : ContDiffOn ℝ 1 d U)
    {Cq CA Cd : ℝ} (hb : ∀ v ∈ U,
      ‖fderiv ℝ q v‖ ≤ Cq ∧ ‖fderiv ℝ A v‖ ≤ CA ∧ ‖fderiv ℝ d v‖ ≤ Cd) :
    let a := fun v z => (q v, clipField R (A v z + d v))
    (∀ z, ContDiffOn ℝ 1 (a · z) U) ∧ (∀ v, Continuous (a v)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ U, ∀ z, ‖fderiv ℝ (a · z) v‖ ≤ Cq + K * (CA * ‖z‖ + Cd) := by
  intro a
  have hr (z : X) : ContDiffOn ℝ 1 (fun v => A v z + d v) U :=
    (hA.clm_apply contDiffOn_const).add hd
  have hc (z : X) : ContDiffOn ℝ 1 (fun v => clipField R (A v z + d v)) U :=
    (clipField_smooth hR).comp_contDiffOn (hr z)
  refine ⟨fun z => hq.prodMk (hc z), fun v => ?_, ?_⟩
  · exact continuous_const.prodMk ((clipField_smooth hR).continuous.comp
      ((A v).continuous.add continuous_const))
  obtain ⟨K, hK, hclip⟩ := clipField_derivative_bounded (X := I) (n := n) hR
  refine ⟨K, hK, fun v hv z => ?_⟩
  obtain ⟨hbq, hbA, hbd⟩ := hb v hv
  have hqv := (hq.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
  have hAv := (hA.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
  have hdv := (hd.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
  have hrv := (hr z |>.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
  have hcv := (clipField_smooth (X := I) (n := n) hR).differentiable (by simp) (A v z + d v)
  have hce : fderiv ℝ (fun t => clipField R (A t z + d t)) v =
      (fderiv ℝ (clipField R) (A v z + d v)).comp
        (fderiv ℝ (fun t => A t z + d t) v) := by
    change fderiv ℝ (clipField R ∘ fun t => A t z + d t) v = _
    exact fderiv_comp v hcv hrv
  have hq₀ : 0 ≤ Cq := (norm_nonneg (fderiv ℝ q v)).trans hbq
  have hbz := affine_sample_fderiv_bound A d v z hAv hdv hbA hbd
  have hbcz : ‖fderiv ℝ (fun t => clipField R (A t z + d t)) v‖ ≤ K * (CA * ‖z‖ + Cd) := by
    rw [hce]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hclip _) hbz (norm_nonneg _) hK)
  have he := (hqv.hasFDerivAt.prodMk
    ((hc z |>.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt).fderiv
  change ‖fderiv ℝ (fun t => (q t, clipField R (A t z + d t))) v‖ ≤ _
  rw [he]
  have hKz : 0 ≤ K * (CA * ‖z‖ + Cd) := (norm_nonneg _).trans hbcz
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hq₀ hKz)
  intro w
  change max ‖fderiv ℝ q v w‖ ‖fderiv ℝ (fun t => clipField R (A t z + d t)) v w‖ ≤ _
  rw [add_mul]
  exact max_le
    (((fderiv ℝ q v).le_opNorm w).trans ((mul_le_mul_of_nonneg_right hbq (norm_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hKz (norm_nonneg _)))))
    (((fderiv ℝ (fun t => clipField R (A t z + d t)) v).le_opNorm w).trans
      ((mul_le_mul_of_nonneg_right hbcz (norm_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg hq₀ (norm_nonneg _)))))

end SigmaModel.SpinContraction
