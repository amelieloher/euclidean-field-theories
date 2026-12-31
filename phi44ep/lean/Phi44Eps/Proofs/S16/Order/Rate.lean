module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.LaplaceTransforms.Calculus
import Phi44Eps.Proofs.Foundations.Spectral.Main
import Phi44Eps.Proofs.Foundations.SpectralCost.Main
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart

/-!
# The response as a function of the rate

Paper `paper/phi44eps.tex`, lines 6179–6192 and 6273 (e.obs.rate, e.obs.half). Let `σ` be the spectral measure of `X_b - E[X_b]`. Then `Γ_κ = ∫ u/(u+κ) dσ` and `E[Y_b²] = ∫ (u/(u+κ))² dσ`, and the identity
`Γ_κ = E[Y_b²] + κ⁻¹ 𝒟(U_b)` gives the energy. The mass of `σ` is the variance of `X_b`, and `σ` has no mass at `0` since the mean is zero.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace Phi44Eps.Proofs

open ObsForm

namespace ObsRate

/-- Bounded functions of the rate are integrable for the spectral measure. -/
private theorem integrable_of_bound {σ : Measure ℝ} [IsFiniteMeasure σ] (h₀ : ∀ᵐ u ∂σ, 0 ≤ u) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ u, 0 ≤ u → |f u| ≤ C) : Integrable f σ :=
  Integrable.of_bound hf.aestronglyMeasurable C (h₀.mono fun u hu => h u hu)

private theorem abs_quot_le {u κ : ℝ} (hu : 0 ≤ u) (hκ : 0 < κ) : |u / (u + κ)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private theorem integrable_quot {σ : Measure ℝ} [IsFiniteMeasure σ] (h₀ : ∀ᵐ u ∂σ, 0 ≤ u) {κ : ℝ} (hκ : 0 < κ) : Integrable (fun u => u / (u + κ)) σ :=
  integrable_of_bound h₀ (by fun_prop) fun _ hu => abs_quot_le hu hκ

private theorem integrable_quot_sq {σ : Measure ℝ} [IsFiniteMeasure σ] (h₀ : ∀ᵐ u ∂σ, 0 ≤ u) {κ : ℝ} (hκ : 0 < κ) : Integrable (fun u => (u / (u + κ)) ^ 2) σ :=
  integrable_of_bound h₀ (C := 1) (by fun_prop) fun u hu => by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_quot_le hu hκ)

/-- The two elementary inequalities before e.obs.half (line 6187). -/
private theorem half_bounds {u κ : ℝ} (hu : 0 ≤ u) (hκ : 0 < κ) :
    (u / (u + κ)) ^ 2 ≤ 2 * (u / (u + κ)) - u / (u + κ / 2) ∧ 2 * (u / (u + κ)) - u / (u + κ / 2) ≤ (u / (u + κ / 2)) ^ 2 := by
  have h₁ : 0 < u + κ := by positivity
  have h₂ : 0 < u + κ / 2 := by positivity
  have e : 2 * (u / (u + κ)) - u / (u + κ / 2) = u / (u + κ) * (u / (u + κ / 2)) := by
    field_simp
    ring
  have h₃ : u / (u + κ) ≤ u / (u + κ / 2) := div_le_div_of_nonneg_left hu h₂ (by linarith)
  have h₄ : 0 ≤ u / (u + κ) := by positivity
  rw [e, pow_two, pow_two]
  exact ⟨mul_le_mul_of_nonneg_left h₃ h₄, mul_le_mul_of_nonneg_right h₃ (h₄.trans h₃)⟩

/-- **The spectral measure of `X_b - E[X_b]`** (line 6180). -/
private theorem exists_spectral {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld} (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) :
    ∃ (σ : Measure ℝ) (L : ℝ → ℝ), IsLaplaceTransform σ L ∧ σ.real univ = Var[M.obs b; M.etaLaw R h] ∧ σ.real {0} = 0 ∧ ∀ κ : ℝ, 0 < κ →
      M.response R h κ b b = ∫ u, u / (u + κ) ∂σ ∧ ∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw R h = ∫ u, (u / (u + κ)) ^ 2 ∂σ := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  obtain ⟨U, hU, e⟩ := exists_etaLaw_eq_gibbsMeasure hM hb
  have hB := isUnit_det_energyRoot hM hb
  have hfc := obsClass_coe hM hb b
  -- the statements for the law `e^{-U}`
  have key : ∀ f : Lp ℝ 2 (M.etaLaw R h), ∃ σ : Measure ℝ, IsSpectralMeasure (M.energyRoot R) (M.etaLaw R h) f σ ∧ σ.real {0} = (∫ φ, f φ ∂M.etaLaw R h) ^ 2 ∧ ∀ κ : ℝ, 0 < κ →
      ⟪f, diffusionResolvent (M.energyRoot R) (M.etaLaw R h) κ f⟫_ℝ = ∫ u, κ / (u + κ) ∂σ ∧
      ‖f - diffusionResolvent (M.energyRoot R) (M.etaLaw R h) κ f‖ ^ 2 = ∫ u, (u / (u + κ)) ^ 2 ∂σ := by
    have hP' := hP
    rw [e] at hP' ⊢
    intro f
    obtain ⟨⟨σ, hσ, -⟩, H⟩ := spectralMeasureResolvent _ (M.energyRoot R) U hB hU hP' f
    exact ⟨σ, hσ, (spectralMeasureEnergy _ (M.energyRoot R) U hB hU hP' f σ hσ).2.2.1, fun κ hκ => ⟨(H σ hσ κ hκ).1, (H σ hσ κ hκ).2.2.1⟩⟩
  obtain ⟨σ, hσ, hσ₀, H⟩ := key (obsClass M R h b)
  have hfin := hσ.isFiniteMeasure
  have h₀ : ∀ᵐ u ∂σ, 0 ≤ u := (measure_eq_zero_iff_ae_notMem.1 hσ.nonneg).mono fun u hu => not_lt.1 hu
  have hobs := memLp_obs hM hb b
  have hmean : ∫ η, obsClass M R h b η ∂M.etaLaw R h = 0 := by
    rw [integral_congr_ae hfc]
    simp only [ObsModel.centred]
    rw [integral_sub (hobs.integrable one_le_two) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hmass : σ.real univ = Var[M.obs b; M.etaLaw R h] := by
    rw [hσ.mass, ← real_inner_self_eq_norm_sq, inner_eq_integral hfc hfc, variance_eq_integral hobs.aestronglyMeasurable.aemeasurable]
    simp only [ObsModel.centred, pow_two]
  refine ⟨σ, _, hσ, hmass, by rw [hσ₀, hmean]; simp, fun κ hκ => ⟨?_, ?_⟩⟩
  · rw [response_eq hM hb, inner_sub_right, real_inner_self_eq_norm_sq, ← hσ.mass, Semigroup.resolventCLM_apply, (H κ hκ).1]
    have i₁ := integrable_quot h₀ hκ
    have e₁ : (fun u => κ / (u + κ)) =ᵐ[σ] fun u => 1 - u / (u + κ) := h₀.mono fun u hu => by
      have : u + κ ≠ 0 := by positivity
      field_simp
      ring
    rw [integral_congr_ae e₁, integral_sub (integrable_const _) i₁, integral_const, smul_eq_mul, mul_one, sub_sub_cancel]
  · rw [← (H κ hκ).2, ← real_inner_self_eq_norm_sq]
    have hY := fast_coe hM hb κ b
    rw [Semigroup.resolventCLM_apply] at hY
    rw [inner_eq_integral hY hY]
    simp only [pow_two]

end ObsRate

open ObsRate

/-- **The response as a function of the rate** (`Phi44Eps.ResponseRate.Stmt`, lines 6181–6192, 6273). -/
theorem responseRate : Phi44Eps.ResponseRate.Stmt := by
  intro M hM R h hb b
  obtain ⟨σ, L, hσ, hmass, hσ₀, H⟩ := exists_spectral hM hb b
  have hfin := hσ.isFiniteMeasure
  have h₀ : ∀ᵐ u ∂σ, 0 ≤ u := (measure_eq_zero_iff_ae_notMem.1 hσ.nonneg).mono fun u hu => not_lt.1 hu
  obtain ⟨-, -, hcalc, hlim, -⟩ := laplaceTransformCalculus σ L hσ
  refine ⟨fun κ hκ => ?_, ?_⟩
  · have hκ' : 0 < κ / 2 := by positivity
    have i₁ := integrable_quot h₀ hκ
    have i₂ := integrable_quot h₀ hκ'
    have j₁ := integrable_quot_sq h₀ hκ
    have j₂ := integrable_quot_sq h₀ hκ'
    have hΓ := (slowPartForm M hM R h hb κ hκ b).2.2.2.2.1
    have hev : (fun k => M.response R h k b b) =ᶠ[𝓝 κ] fun k => ∫ u, u / (u + k) ∂σ := by
      filter_upwards [lt_mem_nhds hκ] with k hk using (H k hk).1
    -- `κ ∫ u/(u+κ)² = Γ - E[Y²]`
    have e₁ : κ * ∫ u, u / (u + κ) ^ 2 ∂σ = M.response R h κ b b - ∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw R h := by
      rw [(H κ hκ).1, (H κ hκ).2, ← integral_sub i₁ j₁, ← integral_const_mul]
      refine integral_congr_ae (h₀.mono fun u hu => ?_)
      have : u + κ ≠ 0 := by positivity
      field_simp
      ring
    have e₂ : -(κ ^ 2)⁻¹ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) = -∫ u, u / (u + κ) ^ 2 ∂σ := by
      have e₃ : κ⁻¹ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) = κ * ∫ u, u / (u + κ) ^ 2 ∂σ := by rw [e₁, hΓ, add_sub_cancel_left]
      have e₄ : (κ ^ 2)⁻¹ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) = κ⁻¹ * (κ⁻¹ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b)) := by
        rw [← mul_assoc, pow_two, mul_inv]
      rw [neg_mul, e₄, e₃, inv_mul_cancel_left₀ hκ.ne']
    have hd : HasDerivAt (fun k => M.response R h k b b) (-∫ u, u / (u + κ) ^ 2 ∂σ) κ := (hcalc κ hκ).2.2.2.2.congr_of_eventuallyEq hev
    have e₅ : ∫ u, (2 * (u / (u + κ)) - u / (u + κ / 2)) ∂σ = 2 * M.response R h κ b b - M.response R h (κ / 2) b b := by
      rw [integral_sub (i₁.const_mul 2) i₂, integral_const_mul, (H κ hκ).1, (H _ hκ').1]
    refine ⟨e₂ ▸ hd, ?_, ?_, ?_, ?_, ?_⟩
    · refine ((hasDerivAt_id' κ).mul hd).congr_deriv ?_
      rw [one_mul, mul_neg, e₁]
      ring
    · rw [← e₅, (H κ hκ).2]
      exact integral_mono_ae j₁ ((i₁.const_mul 2).sub i₂) (h₀.mono fun u hu => (half_bounds hu hκ).1)
    · rw [← e₅, (H _ hκ').2]
      exact integral_mono_ae ((i₁.const_mul 2).sub i₂) j₂ (h₀.mono fun u hu => (half_bounds hu hκ).2)
    · rw [(H κ hκ).1]
      exact integral_nonneg_of_ae (h₀.mono fun u hu => by positivity)
    · rw [(H κ hκ).1, ← hmass]
      calc ∫ u, u / (u + κ) ∂σ ≤ ∫ _, (1 : ℝ) ∂σ := integral_mono_ae i₁ (integrable_const _) (h₀.mono fun u hu => (le_abs_self _).trans (abs_quot_le hu hκ))
        _ = σ.real univ := by rw [integral_const, smul_eq_mul, mul_one]
  · have hm : σ.real (Ioi 0) = Var[M.obs b; M.etaLaw R h] := by
      rw [← hmass]
      refine measureReal_congr ?_
      have h₁ : ∀ᵐ u ∂σ, u ≠ 0 :=
        (measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top σ {0})).1 hσ₀)).mono fun u hu => hu
      refine eventuallyEqSet_univ.2 ?_
      filter_upwards [h₀, h₁] with u h₂ h₃ using lt_of_le_of_ne h₂ h₃.symm
    rw [← hm]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ using ((H κ hκ).1).symm

end Phi44Eps.Proofs
