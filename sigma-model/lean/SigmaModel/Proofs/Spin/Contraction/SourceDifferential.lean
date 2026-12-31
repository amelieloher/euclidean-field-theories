module

public import SigmaModel.Proofs.Spin.Contraction.ReadoutVelocity
public import SigmaModel.Proofs.Spin.Contraction.FixedPoleTest
public import SigmaModel.Proofs.Spin.Contraction.ClippedSample

/-!
# Source derivative in the translated readout formula

L3456–L3459. The chart derivative of the pulled source is its ambient
differential applied to the individual graph velocities.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

/-- The derivative at a readout site, interpreted in ambient spin coordinates. -/
@[expose] noncomputable def siteReadoutVelocity {X : Type} {n : ℕ} (e : Sph n) (g σ : ℝ)
    (z h : X × Fin n → ℝ) (x : X) : Amb n :=
  fderiv ℝ (fun t : Amb n => (spinChartPoint e g σ
      (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n))
    (WithLp.toLp 2 fun j => z (x, j)) (WithLp.toLp 2 fun j => h (x, j))

/-- The chart's directional derivative is the site field of graph velocities. -/
theorem readout_field_hasDerivAt {X : Type} [Fintype X] {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2) (z h : X × Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => ambientConfig (spinChartReadAmbient e g σ (z + t • h)))
      (siteReadoutVelocity e g σ z h) 0 := by
  obtain ⟨_, _, H⟩ := chart_velocity_uniform n
  apply hasDerivAt_pi.mpr
  intro x
  let z₁ : Amb n := WithLp.toLp 2 fun j => z (x, j)
  let h₁ : Amb n := WithLp.toLp 2 fun j => h (x, j)
  exact (H e g σ hσ hg z₁ h₁).1

/-- Readout velocities are tangent, and satisfy a uniform global bound. -/
theorem site_velocity_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {X : Type} (e : Sph n) (g σ : ℝ), 0 < σ →
      |g| * (2 * σ ^ 20) ≤ 1 / 2 → ∀ (z h : X × Fin n → ℝ) (x : X),
      let q := spinChartReadAmbient e g σ z
      let v := siteReadoutVelocity e g σ z h x
      inner ℝ (q x : Amb n) v = 0 ∧
        ‖v‖ ≤ B * |g| * ‖(WithLp.toLp 2 fun j => h (x, j) : Amb n)‖ := by
  obtain ⟨B, hB, H⟩ := chart_velocity_uniform n
  refine ⟨B, hB, ?_⟩
  intro X e g σ hσ hg z h x q v
  exact (H e g σ hσ hg (WithLp.toLp 2 fun j => z (x, j))
    (WithLp.toLp 2 fun j => h (x, j))).2

private theorem readout_smooth {X : Type} [Fintype X] {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2) :
    ContDiff ℝ 1 (fun z : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient e g σ z)) := by
  have heq : (fun z : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient e g σ z)) =
      fun z => ambientChartReadout g σ ((e : Amb n), z) :=
    funext fun z => (ambientChartReadout_agrees e hσ (hg.trans_lt (by norm_num)) z).symm
  rw [heq]
  exact (ambientChartReadout_smooth hσ (hg.trans_lt (by norm_num))).comp
    (contDiff_const.prodMk contDiff_id)

private theorem readout_fderiv_apply {X : Type} [Fintype X] {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2) (z h : X × Fin n → ℝ) :
    fderiv ℝ (fun z => ambientConfig (spinChartReadAmbient e g σ z)) z h =
      siteReadoutVelocity e g σ z h := by
  let read := fun z : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient e g σ z)
  have hread : ContDiff ℝ 1 read := readout_smooth e hσ hg
  have ha : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add z
  have hz : z + (0 : ℝ) • h = z := by simp
  have hd := (hread.differentiable (by simp) z).hasFDerivAt
  rw [← hz] at hd
  have H := hd.comp_hasDerivAt 0 ha
  rw [hz] at H
  exact H.unique (readout_field_hasDerivAt e hσ hg z h)

/-- Differentiate the source at a pulled input chart field. -/
theorem source_derivative_readout {X S : Type} [Fintype X] [Fintype S] {n : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2)
    (f : (S → Amb n) → E) (hf : ContDiff ℝ 1 f) (ι : S → X)
    (z h : X × Fin n → ℝ) :
    let q := fun y => spinChartReadAmbient e g σ z (ι y)
    let v := fun y => siteReadoutVelocity e g σ z h (ι y)
    let F := fun z => f (fun y => spinChartReadAmbient e g σ z (ι y))
    fderiv ℝ F z h = fderiv ℝ f (ambientConfig q) v := by
  intro q v F
  let read := fun z : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient e g σ z)
  let pull : (X → Amb n) →L[ℝ] (S → Amb n) :=
    ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (R := ℝ) (ι y)
  have hread : ContDiff ℝ 1 read := readout_smooth e hσ hg
  have hP : ContDiff ℝ 1 (pull ∘ read) := pull.contDiff.comp hread
  have hDiff := (hf.differentiable (by simp) (pull (read z)))
  have hP' := hP.differentiable (by simp) z
  change fderiv ℝ (f ∘ (pull ∘ read)) z h = _
  rw [fderiv_comp z hDiff hP', fderiv_comp z pull.differentiableAt
    (hread.differentiable (by simp) z), ContinuousLinearMap.fderiv]
  change fderiv ℝ f (pull (read z)) (pull (fderiv ℝ read z h)) = _
  rw [show fderiv ℝ read z h = siteReadoutVelocity e g σ z h from readout_fderiv_apply e hσ hg z h]
  rfl

end SigmaModel.SpinContraction

