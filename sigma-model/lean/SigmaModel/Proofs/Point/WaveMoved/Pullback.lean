module

public import SigmaModel.Proofs.Point.WaveMoved.Density
public import SigmaModel.Proofs.Point.FreeHeat.Pullback

/-! Bounded pullbacks and their adjoint pairings for Gibbs spin turns (L7429). -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.WaveMoved

open Bg

noncomputable section

variable {n t w : ℕ}

local notation "Ω" => Config (Site t w) n

/-- Gibbs data used in the rotation comparison. -/
structure GibbsData (β : ℝ) (μ : Measure Ω) : Prop where
  dim_pos : 0 < n
  period_t : t = 0 ∨ 3 ≤ t
  period_w : w = 0 ∨ 3 ≤ w
  beta_pos : 0 < β
  gibbs : IsGibbsLaw β μ

@[expose] def turnCost (β : ℝ) (g : Amb n ≃ₗᵢ[ℝ] Amb n) : ℝ :=
  4 * β * ‖g.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Amb n)‖

theorem turn_map_le {β : ℝ} {μ : Measure Ω} (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    μ.map (turn y g) ≤ ENNReal.ofReal (Real.exp (turnCost β g)) • μ := by
  rw [turn_map L.dim_pos L.period_t L.period_w μ L.gibbs, ← withDensity_const]
  apply withDensity_mono
  apply Eventually.of_forall
  intro q
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |logRatio β y g q| := le_abs_self _
    _ ≤ 4 * β * ‖g.symm (q y : Amb n) - (q y : Amb n)‖ :=
      logRatio_bound β L.beta_pos.le y g q
    _ ≤ turnCost β g := by
      have h := (g.symm.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (Amb n)).le_opNorm (q y : Amb n)
      rw [LocScore.spinNorm, mul_one] at h
      exact mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) L.beta_pos.le)

/-- Turn on the first factor of a labelled spin. -/
@[expose] def formTurn (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Ω × Site t w → Ω × Site t w := Prod.map (turn y g) id

theorem measurable_formTurn (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measurable (formTurn y g) :=
  (measurable_turn y g).prodMap measurable_id

theorem formTurn_map_le {β : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (L : GibbsData β μ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    (μ.prod Measure.count).map (formTurn y g) ≤
      ENNReal.ofReal (Real.exp (turnCost β g)) • μ.prod Measure.count := by
  rw [formTurn, ← Measure.map_prod_map _ _ (measurable_turn y g) measurable_id,
    Measure.map_id, ← Measure.prod_smul_left]
  exact Measure.prod_mono (turn_map_le L y g) le_rfl

def pullScalar {β : ℝ} {μ : Measure Ω} (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) : FunL2 μ →L[ℂ] FunL2 μ :=
  FreeHeat.pullLp (measurable_turn y g) ENNReal.ofReal_ne_top (turn_map_le L y g)

def pullForm {β : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) : FormL2 μ →L[ℂ] FormL2 μ :=
  FreeHeat.pullLp (measurable_formTurn y g) ENNReal.ofReal_ne_top (formTurn_map_le L y g)

theorem pullScalar_ae {β : ℝ} {μ : Measure Ω} (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (f : FunL2 μ) :
    pullScalar L y g f =ᵐ[μ] fun q => f (turn y g q) :=
  FreeHeat.pullLp_ae _ _ _ _

theorem pullForm_ae {β : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a : FormL2 μ) :
    pullForm L y g a =ᵐ[μ.prod Measure.count] fun z => a (formTurn y g z) :=
  FreeHeat.pullLp_ae _ _ _ _

theorem pullScalar_norm {β : ℝ} {μ : Measure Ω} (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (f : FunL2 μ) :
    ‖pullScalar L y g f‖ ≤ Real.sqrt (Real.exp (turnCost β g)) * ‖f‖ :=
  FreeHeat.pullLp_norm_le _ (Real.exp_nonneg _) _ _

theorem turn_quasi {β : ℝ} {μ : Measure Ω} (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measure.QuasiMeasurePreserving (turn y g) μ μ :=
  ⟨measurable_turn y g, Measure.absolutelyContinuous_of_le_smul (turn_map_le L y g)⟩

theorem formTurn_quasi {β : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measure.QuasiMeasurePreserving (formTurn y g) (μ.prod Measure.count)
      (μ.prod Measure.count) :=
  ⟨measurable_formTurn y g, Measure.absolutelyContinuous_of_le_smul (formTurn_map_le L y g)⟩

/-- The adjoint pairing of a pullback along an invertible map of known density. -/
theorem pull_inner {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : X ≃ᵐ X) {r : X → ℝ} (hr : Measurable r) (hr₀ : ∀ q, 0 ≤ r q)
    (he : ν.map e = ν.withDensity (fun q => ENNReal.ofReal (r q)))
    {a b c : Lp E 2 ν} (hc : c =ᵐ[ν] fun q => b (e q)) :
    ⟪a, c⟫_ℂ = ∫ q, r q • ⟪a (e.symm q), b q⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  calc
    _ = ∫ q, ⟪a q, b (e q)⟫_ℂ ∂ν :=
      integral_congr_ae (hc.mono fun q hq => by rw [hq])
    _ = ∫ q, ⟪a (e.symm q), b q⟫_ℂ ∂ν.map e := by
      rw [e.measurableEmbedding.integral_map]
      simp
    _ = _ := by
      rw [he, integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hr₀ _)]

theorem pull_inner_integrable {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : X ≃ᵐ X) {r : X → ℝ} (hr : Measurable r) (hr₀ : ∀ q, 0 ≤ r q)
    (he : ν.map e = ν.withDensity (fun q => ENNReal.ofReal (r q)))
    {a b c : Lp E 2 ν} (hc : c =ᵐ[ν] fun q => b (e q)) :
    Integrable (fun q => r q • ⟪a (e.symm q), b q⟫_ℂ) ν := by
  have h : Integrable (fun q => ⟪a (e.symm q), b q⟫_ℂ) (ν.map e) := by
    rw [e.measurableEmbedding.integrable_map_iff]
    apply (L2.integrable_inner a c).congr
    filter_upwards [hc] with q hq
    simp [Function.comp_apply, hq]
  rw [he, integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (hr₀ _)] using h

theorem pullScalar_inner {β : ℝ} {μ : Measure Ω} (L : GibbsData β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (f b : FunL2 μ) :
    ⟪f, pullScalar L y g b⟫_ℂ =
      ∫ q, Real.exp (logRatio β y g q) • ⟪f (turn y g.symm q), b q⟫_ℂ ∂μ :=
  pull_inner (turnEquiv y g)
    ((Real.continuous_exp.comp (continuous_logRatio β y g)).measurable)
    (fun _ => Real.exp_nonneg _) (turn_map L.dim_pos L.period_t L.period_w μ L.gibbs y g)
    (pullScalar_ae L y g b)

end

end SigmaModel.WaveMoved
