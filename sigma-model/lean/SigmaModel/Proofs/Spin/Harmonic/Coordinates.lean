module

public import SigmaModel.Defs.Spin.Chart
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Clipped coordinates for SpinHarmonicExpansion

The cutoff in L3295 and the region used in L3472. The coordinate derivative has
an operator norm bound independent of the number of sites and the cutoff radius.
-/

public section

noncomputable section

namespace SigmaModel.SpinHarmonic

open scoped RealInnerProductSpace

private def toAmbient (n : ℕ) : (Fin n → ℝ) →L[ℝ] Amb n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap

private def project {n : ℕ} (e : Sph n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)

private theorem project_apply {n : ℕ} (e : Sph n) (v : Amb n) :
    project e v = Bg.spinProj e v := rfl

private theorem norm_project_le {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖project e v‖ ≤ ‖v‖ := by
  rw [project_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Bg.spinProj, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_right, real_inner_comm v (e : Amb n)]
  simp only [sq_abs, show ‖(e : Amb n)‖ = 1 by simp, mul_one]
  nlinarith [sq_nonneg (inner ℝ (e : Amb n) v)]

private def atSite {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (x : X) :
    (X × Fin n → ℝ) →L[ℝ] Amb n :=
  (project e).comp ((toAmbient n).comp
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (x, j)))

private theorem norm_atSite {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (x : X) :
    ‖atSite e x‖ ≤ ‖toAmbient n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  refine (norm_project_le _ _).trans (((toAmbient n).le_opNorm _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j => norm_le_pi_norm z (x, j)

/-- The chart's clipped input, regarded as an ambient vector at each site. -/
@[expose] def clipped {X : Type} {n : ℕ} (e : Sph n) (σ : ℝ)
    (z : X × Fin n → ℝ) : X → Amb n :=
  fun x => (spinChartClip σ (spinChartProject e z x) : Amb n)

private theorem cutoff_plateau :
    ∀ s ≤ (1 : ℝ), Bg.descendingCutoff 1 2 s = 1 := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 1
  exact (h 1 2 (by norm_num)).2.2.1

private theorem cutoff_hasDeriv_zero {s : ℝ} (hs : s ≤ 1) :
    HasDerivAt (Bg.descendingCutoff 1 2) 0 s := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 1
  have hd := ((h 1 2 (by norm_num)).1.differentiable (by simp) s).hasDerivAt
  have hzero : HasDerivWithinAt (Bg.descendingCutoff 1 2) 0 (Set.Iic 1) s :=
    (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt.congr cutoff_plateau (cutoff_plateau s hs)
  have huniq := uniqueDiffOn_Iic 1 s hs
  have he := hd.hasDerivWithinAt.derivWithin huniq
  rw [hzero.derivWithin huniq] at he
  simpa only [← he] using hd

private def radial {n : ℕ} (R : ℝ) (v : Amb n) : Amb n :=
  Bg.descendingCutoff 1 2 (‖v‖ / R) • v

private theorem radial_eq {n : ℕ} {R : ℝ} (hR : 0 < R) {v : Amb n} (hv : ‖v‖ ≤ R) :
    radial R v = v := by
  rw [radial, cutoff_plateau _ ((div_le_one hR).mpr hv), one_smul]

private theorem radial_hasFDerivAt {n : ℕ} {R : ℝ} (hR : 0 < R) {v : Amb n} (hv : ‖v‖ ≤ R) :
    HasFDerivAt (radial R) (ContinuousLinearMap.id ℝ (Amb n)) v := by
  by_cases hzero : v = 0
  · subst v
    have he : radial R =ᶠ[nhds (0 : Amb n)] id := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : Amb n)‖ < R by simpa using hR)] with v hv
      exact radial_eq hR hv.le
    exact (ContinuousLinearMap.id ℝ (Amb n)).hasFDerivAt.congr_of_eventuallyEq he
  · have hn : DifferentiableAt ℝ (fun w : Amb n => ‖w‖) v :=
      (contDiffAt_norm ℝ (n := 1) hzero).differentiableAt (by norm_num)
    have hnorm : DifferentiableAt ℝ (fun w : Amb n => ‖w‖ / R) v := by
      simpa only [div_eq_mul_inv] using hn.mul_const R⁻¹
    have hcut := ((cutoff_hasDeriv_zero ((div_le_one hR).mpr hv)).hasFDerivAt.comp
      v hnorm.hasFDerivAt)
    have h := hcut.smul (ContinuousLinearMap.id ℝ (Amb n)).hasFDerivAt
    change HasFDerivAt ((Bg.descendingCutoff 1 2 ∘ fun w : Amb n => ‖w‖ / R) • id) _ v
    simpa [cutoff_plateau _ ((div_le_one hR).mpr hv)] using h

private theorem clipped_site_eq {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (σ : ℝ)
    (z : X × Fin n → ℝ) (x : X) :
    clipped e σ z x = radial (σ ^ 20) (atSite e x z) := rfl

private theorem projected_size {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    {σ : ℝ} (hσ : 1 ≤ σ) (z : X × Fin n → ℝ)
    (hz : ∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x, j) : Amb n)‖ ≤ σ ^ 18)
    (x : X) :
    ‖atSite e x z‖ ≤ σ ^ 18 ∧ ‖atSite e x z‖ ≤ σ ^ 20 := by
  have hu := (norm_project_le e _).trans (hz x)
  exact ⟨hu, hu.trans (pow_le_pow_right₀ hσ (by norm_num))⟩

theorem clipped_norm {X : Type} [Fintype X] {n : ℕ} (e : Sph n) {σ : ℝ} (hσ : 1 ≤ σ)
    (z : X × Fin n → ℝ)
    (hz : ∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x, j) : Amb n)‖ ≤ σ ^ 18) :
    ‖clipped e σ z‖ ≤ σ ^ 18 := by
  have hR : 0 < σ ^ 20 := pow_pos (zero_lt_one.trans_le hσ) _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  have h := projected_size e hσ z hz x
  rw [clipped_site_eq, radial_eq hR h.2]
  exact h.1

theorem clipped_derivative_bound (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {X : Type} [Fintype X] (e : Sph n) {σ : ℝ}, 1 ≤ σ →
      ∀ (z : X × Fin n → ℝ),
        (∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x, j) : Amb n)‖ ≤ σ ^ 18) →
        DifferentiableAt ℝ (clipped e σ) z ∧ ‖fderiv ℝ (clipped e σ) z‖ ≤ D := by
  refine ⟨‖toAmbient n‖, norm_nonneg _, ?_⟩
  intro X _ e σ hσ z hz
  have hR : 0 < σ ^ 20 := pow_pos (zero_lt_one.trans_le hσ) _
  have h_at (x : X) : HasFDerivAt (fun v => clipped e σ v x) (atSite e x) z := by
    have h := radial_hasFDerivAt hR (projected_size e hσ z hz x).2
    simp only [clipped_site_eq]
    change HasFDerivAt (radial (σ ^ 20) ∘ atSite e x) (atSite e x) z
    simpa only [ContinuousLinearMap.id_comp] using h.comp z (atSite e x).hasFDerivAt
  have h := hasFDerivAt_pi.mpr h_at
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  exact ContinuousLinearMap.norm_pi_le_of_le (norm_atSite e) (norm_nonneg _)

end SigmaModel.SpinHarmonic
