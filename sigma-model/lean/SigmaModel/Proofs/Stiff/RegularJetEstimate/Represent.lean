module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.CutGeometry
public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# `RegularJetEstimate`: the second order expansion of the localized regular integral

P2:L2708–2735. For a potential which is read through rotated tangent coordinates and whose term
of degree two is the precision plus a constant, the localized sphere integral has the second
order expansion of the Gaussian integral of the terms of degree four and six.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology Matrix

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The sphere integral which both charts represent. -/
@[expose] noncomputable def sphInt (D : ConditionalData g d) (F0 : ℝ) (v : g.Y → Amb d)
    (r s : ℝ) : ℝ :=
  ∫ q, sphTest D F0 (spinV (s • v)) r s q ∂productUnif g.X (d+1)

/-- The change of variables `z = s (w0 + y)`. -/
theorem integral_scale_shift {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) (w0 : ι → ℝ) {s : ℝ}
    (hs : 0 < s) :
    ∫ z, F z = s ^ Fintype.card ι * ∫ y, F (s • (w0 + y)) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (ι → ℝ)) F s (hR := hs.le)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have h1 : ∫ y, F (s • (w0 + y)) = ∫ x, F (s • x) :=
    integral_add_left_eq_self (fun x => F (s • x)) w0
  rw [h1, h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs _).ne', one_mul]

/-- The normalizing factor of the Gaussian with covariance inverse to the precision. -/
@[expose] noncomputable def gaussConst (D : ConditionalData g d) : ℝ :=
  (Real.sqrt D.covariance.det *
    (2 * Real.pi) ^ ((Fintype.card (g.X × Fin d) : ℝ) / 2))⁻¹

theorem covariance_posDef (D : ConditionalData g d) (hpos : D.stiffness.PosDef)
    (hinv : D.stiffness⁻¹ = D.covariance) : D.covariance.PosDef := hinv ▸ hpos.inv

theorem gaussConst_pos (D : ConditionalData g d) (hpos : D.stiffness.PosDef)
    (hinv : D.stiffness⁻¹ = D.covariance) : 0 < gaussConst D := by
  have h1 := (covariance_posDef D hpos hinv).det_pos
  have h2 : (0:ℝ) < 2 * Real.pi := by positivity
  exact inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr h1) (Real.rpow_pos_of_pos h2 _))

/-- The Gaussian with covariance inverse to the precision, against Lebesgue measure. -/
theorem integral_gaussian_stiffness (D : ConditionalData g d) (hpos : D.stiffness.PosDef)
    (hinv : D.stiffness⁻¹ = D.covariance) (f : (g.X × Fin d → ℝ) → ℝ) :
    ∫ y, f y ∂Bg.gaussianCoords 0 D.covariance =
      gaussConst D * ∫ y, Real.exp (-((y ⬝ᵥ (D.stiffness *ᵥ y)) / 2)) * f y := by
  have hC := covariance_posDef D hpos hinv
  have hCi : D.covariance⁻¹ = D.stiffness := by
    rw [← hinv]
    exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)
  have hk0 := gaussConst_pos D hpos hinv
  have hd : Bg.gaussianCoords 0 D.covariance = volume.withDensity fun y =>
      ENNReal.ofReal (gaussConst D * Real.exp (-((y ⬝ᵥ (D.stiffness *ᵥ y)) / 2))) := by
    rw [Bg.GaussianDensity.proof 0 D.covariance hC]
    refine congrArg _ (funext fun y => ?_)
    rw [sub_zero, hCi, neg_div]
    rfl
  have hm : Measurable fun y : g.X × Fin d → ℝ =>
      ENNReal.ofReal (gaussConst D * Real.exp (-((y ⬝ᵥ (D.stiffness *ᵥ y)) / 2))) := by
    have h1 : Continuous fun y : g.X × Fin d → ℝ => y ⬝ᵥ (D.stiffness *ᵥ y) :=
      Continuous.dotProduct continuous_id
        (Continuous.matrix_mulVec continuous_const continuous_id)
    exact (((h1.div_const 2).neg.rexp).const_mul _).measurable.ennreal_ofReal
  rw [hd, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg hk0.le (Real.exp_nonneg _)), smul_eq_mul, mul_assoc]

/-- The sphere integral as a Gaussian expectation with a sharp cut. -/
theorem sphInt_eq (D : ConditionalData g d) (hpos : D.stiffness.PosDef)
    (hinv : D.stiffness⁻¹ = D.covariance)
    (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ)
    (M : (g.Y → Amb d) → g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    {rp : ℝ} (hpot : ∀ p, ‖p‖ < rp → Φ p = sphEnergy D (spinV p.1) (rotField (M p.1) p.2))
    (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) (σ : ℝ) {r s : ℝ}
    (h : SmallScale M v w0 r s) (hr4 : r ≤ 1/4) (hrp : r ≤ rp/2) :
    sphArea d ^ Fintype.card g.X * sphInt D (Φ 0) v r s =
      s ^ Fintype.card (g.X × Fin d) * Real.exp (-σ) * (gaussConst D)⁻¹ *
        ∫ y, (cutSet M v w0 r s).indicator (fun y => Real.exp (-cutExp D Φ v w0 σ s y)) y
          ∂Bg.gaussianCoords 0 D.covariance := by
  have hr0 : 0 < r :=
    lt_of_le_of_lt (mul_nonneg h.1.le (add_nonneg zero_le_one (norm_nonneg w0))) h.2.2.1
  have hMq : ∀ x, ‖M (s • v) x (pole d) - pole d‖ < 1/4 := fun x =>
    (h.2.2.2.2 x).trans_le (by linarith only [hr4, hr0])
  have hch := sphTest_integral D (Φ 0) (spinV (s • v)) r s (M (s • v)) hr4 hMq
  have hk := (gaussConst_pos D hpos hinv).ne'
  unfold sphInt
  rw [← hch, integral_scale_shift _ w0 h.1, integral_gaussian_stiffness D hpos hinv]
  simp only [coordTest_eq D Φ hpot σ h hr4 hrp]
  rw [integral_const_mul]
  field_simp

/-- The second order expansion of the sphere integral in one pair of charts. -/
theorem sphInt_expansion (D : ConditionalData g d) (hpos : D.stiffness.PosDef)
    (hinv : D.stiffness⁻¹ = D.covariance)
    (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) (hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ 0)
    (heven : ∀ᶠ p in 𝓝 0, Φ (-p) = Φ p)
    (M : (g.Y → Amb d) → g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    (hM : ∀ x, Tendsto (fun v => M v x (pole d)) (𝓝 0) (𝓝 (pole d)))
    (hsph : ∀ᶠ p in 𝓝 0, Φ p = sphEnergy D (spinV p.1) (rotField (M p.1) p.2))
    (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) (σ : ℝ)
    (hσ : ∀ y, taylorTerm Φ 2 (v, w0 + y) = (y ⬝ᵥ (D.stiffness *ᵥ y)) / 2 + σ) :
    Integrable (act2 Φ v w0) (Bg.gaussianCoords 0 D.covariance) ∧
    Integrable (act4 Φ v w0) (Bg.gaussianCoords 0 D.covariance) ∧
    Integrable (fun y => act2 Φ v w0 y^2) (Bg.gaussianCoords 0 D.covariance) ∧
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r, 0 < r → r ≤ r0 → ∃ I : ℝ → ℝ,
      Tendsto (fun s => (I s - 1 +
        s^2 * (∫ y, act2 Φ v w0 y ∂Bg.gaussianCoords 0 D.covariance) +
        s^4 * (∫ y, (act4 Φ v w0 y - act2 Φ v w0 y^2/2)
          ∂Bg.gaussianCoords 0 D.covariance)) / s^4) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), sphArea d ^ Fintype.card g.X * sphInt D (Φ 0) v r s =
        s ^ Fintype.card (g.X × Fin d) * Real.exp (-σ) * (gaussConst D)⁻¹ * I s := by
  set μ := Bg.gaussianCoords 0 D.covariance with hμ
  have : IsGaussian μ := by
    rw [hμ]
    unfold Bg.gaussianCoords
    exact isGaussian_map_of_measurable
      (L := (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : g.X × Fin d => ℝ)).toContinuousLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : g.X × Fin d => ℝ)).continuous.measurable
  obtain ⟨C, hC, hCint⟩ := IsGaussian.exists_integrable_exp_sq μ
  obtain ⟨ε, hε⟩ : ∃ ε, ε = C/2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ half_pos hC
  have hint : Integrable (fun y => Real.exp (2*ε*‖y‖^2)) μ := by
    have h : 2*ε = C := by rw [hε]; ring
    rw [h]
    exact hCint
  obtain ⟨CT, rT, hCT, hrT, hT⟩ := even_taylor hΦ heven
  obtain ⟨rc, hrc, hcont⟩ := exists_ball_contDiffOn hΦ
  obtain ⟨rp, hrp, hpot'⟩ := Metric.eventually_nhds_iff.mp hsph
  have hpot : ∀ p, ‖p‖ < rp → Φ p = sphEnergy D (spinV p.1) (rotField (M p.1) p.2) :=
    fun p hp => hpot' (by rwa [dist_zero_right])
  set K := repConst Φ CT v w0 with hK
  have hK0 : 0 ≤ K := (repConst_parts Φ hCT v w0).1
  have h2b := abs_act2_le Φ hCT v w0
  have h4b := abs_act4_le Φ hCT v w0
  have h2m := continuous_act2 Φ v w0
  have h4m := continuous_act4 Φ v w0
  refine ⟨integrable_of_growth μ hε0 hint 4 _ h2m K hK0 h2b,
    integrable_of_growth μ hε0 hint 6 _ h4m K hK0 h4b, ?_, ?_⟩
  · refine integrable_of_growth μ hε0 hint 8 _ (h2m.pow 2) (K^2) (sq_nonneg K) fun y => ?_
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (h2b y) 2).trans_eq (by ring)
  obtain ⟨ρ, hρ0, hρ1, hsmall⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 6*K*ρ^2 ≤ ε := by
    refine ⟨min 1 (ε/(6*K+1)), lt_min one_pos (div_pos hε0 (by linarith only [hK0])),
      min_le_left _ _, ?_⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min 1 (ε/(6*K+1)) := ⟨_, rfl⟩
    have h0 : 0 ≤ ρ := hρ ▸ le_min zero_le_one (div_nonneg hε0.le (by linarith only [hK0]))
    have h1 : ρ ≤ ε/(6*K+1) := hρ ▸ min_le_right _ _
    have h2 : ρ ≤ 1 := hρ ▸ min_le_left _ _
    rw [← hρ]
    rw [le_div_iff₀ (by linarith only [hK0])] at h1
    have h3 : ρ^2 ≤ ρ := by nlinarith only [h0, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 6*K by linarith only [hK0])
    linarith only [h1, h4, h0]
  refine ⟨min (1/4) (min (ρ/3) (min (rp/2) (min (rT/2) (rc/2)))),
    lt_min (by norm_num) (lt_min (by linarith only [hρ0]) (lt_min (by linarith only [hrp])
      (lt_min (by linarith only [hrT]) (by linarith only [hrc])))), fun r hr hr0 => ?_⟩
  simp only [le_min_iff] at hr0
  obtain ⟨hr4, hrρ, hrpot, hrT', hrc'⟩ := hr0
  have hbasic := eventually_smallScale M hM v w0 hr
  have hW := fieldW_nonneg (g := g) w0
  have hρ₀ : 0 < r/(4*(fieldW g d w0+1)) := div_pos hr (by linarith only [hW])
  refine ⟨fun s => ∫ y, (cutSet M v w0 r s).indicator
    (fun y => Real.exp (-cutExp D Φ v w0 σ s y)) y ∂μ, ?_, ?_⟩
  · refine laplace_expansion μ hε0 hK0 hρ1 hρ₀ hsmall hint
      (cutSet M v w0 r) (cutExp D Φ v w0 σ) (act2 Φ v w0) (act4 Φ v w0) h2m h4m h2b h4b
      ?_ ?_ ?_ ?_
    · filter_upwards [hbasic] with s hs
      exact aestronglyMeasurable_cut D Φ hcont.continuousOn σ hs hr4 hrc' μ
    · filter_upwards [hbasic] with s hs y hy
      exact (cut_inner hs hy).2.1.trans (by linarith only [hrρ])
    · filter_upwards [hbasic] with s hs y hy
      exact cut_outer hs hr4 hy
    · filter_upwards [hbasic] with s hs y hy
      exact cut_remainder D Φ hCT hT σ hσ hs hr4 hrT' hy
  · filter_upwards [hbasic] with s hs
    exact sphInt_eq D hpos hinv Φ M hpot v w0 σ hs hr4 hrpot

end SigmaModel.RegularJetEstimate
