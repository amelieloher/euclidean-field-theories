module

public import SigmaModel.Proofs.Spin.ActionExpansion.Chart
public import SigmaModel.Defs.Spin.Auxiliary

/-!
# Local tangent readout for SpinActionExpansion

L3293–L3296 and L3472 use a common pole. The output tangent at the central
block is zero and the other output tangents are the projected coordinates.
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

/-- The projection of a finite field of coordinate arrays into the common tangent plane. -/
def tangentFieldCLM {J : Type} [Fintype J] {n : ℕ} (e : Sph n) :
    (J × Fin n → ℝ) →L[ℝ] (J → Amb n) :=
  ContinuousLinearMap.pi fun j =>
    (chartTangentCLM e).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j, i)))

theorem tangentFieldCLM_apply {J : Type} [Fintype J] {n : ℕ} (e : Sph n)
    (z : J × Fin n → ℝ) (j : J) :
    tangentFieldCLM e z j = (spinChartProject e z j : Amb n) := by
  simp only [tangentFieldCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, chartTangentCLM_apply,
    spinChartProject]
  rfl

theorem tangentFieldCLM_norm_le {J : Type} [Fintype J] {n : ℕ} (e : Sph n) :
    ‖tangentFieldCLM (J := J) e‖ ≤ Real.sqrt n := by
  refine ContinuousLinearMap.opNorm_le_bound (f := tangentFieldCLM (J := J) e)
    (Real.sqrt_nonneg _) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).2 ?_
  intro j
  rw [tangentFieldCLM_apply]
  exact norm_projectCoordinates_le e v j

theorem outputAt_coords {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (e : Sph n) (w : (spinAux L r).Grp 1 × Fin n → ℝ) (Y : (spinAux L r).Grp 1)
    (hg : spinNoise D.b ≠ 0) (hσ : 0 < D.σ)
    (hw : ‖spinChartProject e w Y‖ ≤ D.σ ^ 20)
    (hgw : ‖spinNoise D.b • spinChartProject e w Y‖ ≤ 1) :
    D.coords (D.outputAt e w) Y = if Y = 0 then 0 else (spinChartProject e w Y : Amb n) := by
  have he : SpinAuxiliary.pole (D.outputAt e w) = e := by
    simp [SpinAuxiliary.pole, SpinAuxiliary.outputAt]
  rw [SpinAuxiliary.coords, he]
  by_cases hY : Y = 0
  · simp [SpinAuxiliary.outputAt, hY, Bg.spinProj]
  · rw [ite_eq_right hY]
    have hread : (D.outputAt e w Y : Amb n) =
        Bg.spinGraphChart e (spinNoise D.b • spinChartProject e w Y) := by
      simp only [SpinAuxiliary.outputAt, hY, ite_false, spinChartReadAmbient]
      exact chartPoint_eq_graph e hσ _ hw hgw
    rw [hread, graphChart_project]
    change (spinNoise D.b)⁻¹ •
      (spinNoise D.b • (spinChartProject e w Y : Amb n)) = _
    rw [inv_smul_smul₀ hg]

theorem spinChartRead_zero {J : Type} [Fintype J] {n : ℕ} (e : Sph n) (g σ : ℝ) :
    spinChartReadAmbient (X := J) e g σ 0 = fun _ => e := by
  classical
  funext j
  apply Subtype.ext
  have hz : spinChartProject (X := J) e 0 j = 0 := by
    apply Subtype.ext
    have hzv : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Amb n) = 0 := rfl
    simp [spinChartProject, Bg.spinProj, hzv]
  have hs : Bg.spinGraphChart e (0 : Bg.SpinTangent e) = (e : Amb n) := by
    simp [Bg.spinGraphChart]
  simp only [spinChartReadAmbient, hz, spinChartPoint, spinChartClip, smul_zero, hs,
    e.property, dite_true]

/-- Local tangent coordinates with specified zero-output slots. -/
def tangentMaskCLM {J : Type} [Fintype J] {n : ℕ} (e : Sph n) (keep : J → Bool) :
    (J × Fin n → ℝ) →L[ℝ] (J → Amb n) :=
  ContinuousLinearMap.pi fun j => if keep j then
    (ContinuousLinearMap.proj j).comp (tangentFieldCLM e) else 0

theorem tangentMaskCLM_apply {J : Type} [Fintype J] {n : ℕ} (e : Sph n) (keep : J → Bool)
    (z : J × Fin n → ℝ) (j : J) :
    tangentMaskCLM e keep z j = if keep j then (spinChartProject e z j : Amb n) else 0 := by
  by_cases h : keep j <;> simp [tangentMaskCLM, h, tangentFieldCLM_apply]

theorem tangentMaskCLM_norm_le {J : Type} [Fintype J] {n : ℕ} (e : Sph n) (keep : J → Bool) :
    ‖tangentMaskCLM e keep‖ ≤ Real.sqrt n := by
  refine ContinuousLinearMap.opNorm_le_bound (f := tangentMaskCLM e keep)
    (Real.sqrt_nonneg _) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).2 ?_
  intro j
  rw [tangentMaskCLM_apply]
  by_cases h : keep j
  · simp only [h, ite_true]
    exact norm_projectCoordinates_le e v j
  · simp [h, mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (norm_nonneg v)]

/-- The coordinate field is exactly the unclipped graph readout on a strict
box. This form is convenient for transporting the finite local terms. -/
theorem graphRead_eq_ambient {J : Type} [Fintype J] {n : ℕ}
    (e : Sph n) (g σ : ℝ) (z : J × Fin n → ℝ) (j : J) (hσ : 0 < σ)
    (hz : ‖spinChartProject e z j‖ ≤ σ ^ 20) (hg : ‖g • spinChartProject e z j‖ ≤ 1) :
    (spinChartReadAmbient e g σ z j : Amb n) =
      ambientGraph e (g • tangentFieldCLM e z j) := by
  rw [tangentFieldCLM_apply]
  rw [spinChartReadAmbient, chartPoint_eq_graph e hσ _ hz hg]
  rfl

end

end SigmaModel.SpinActionExpansion
