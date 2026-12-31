module

public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Conditional Jensen for tests depending jointly on the conditioned and conditioning variables
(L3813, L3862). Use this form with the composition-product law of adjacent levels or the full
future; `Bg.LpTools.proof` already handles tests of the sampled variable alone. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Tools

/-- A conditional mean of a joint test contracts its L^p norm, for finite p at least one. -/
theorem compProd_jensen {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure S) [SFinite μ]
    (κ : Kernel S T) [IsMarkovKernel κ] (p : ℝ) (hp : 1 ≤ p) (f : S × T → E)
    (hf : MemLp f (ENNReal.ofReal p) (μ ⊗ₘ κ)) :
    (∀ᵐ s ∂μ, MemLp (fun t => f (s, t)) (ENNReal.ofReal p) (κ s)) ∧
      MemLp (fun s => ∫ t, f (s, t) ∂κ s) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun s => ∫ t, f (s, t) ∂κ s) (ENNReal.ofReal p) μ ≤
        eLpNorm f (ENNReal.ofReal p) (μ ⊗ₘ κ) := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable
  have hae : ∀ᵐ s ∂μ, (fun t => f (s, t)) =ᵐ[κ s] fun t => g (s, t) :=
    Measure.ae_ae_of_ae_compProd hfg
  have hcongr : (fun s => ∫ t, f (s, t) ∂κ s) =ᵐ[μ] fun s => ∫ t, g (s, t) ∂κ s := by
    filter_upwards [hae] with s hs using integral_congr_ae hs
  have hgL := (memLp_congr_ae hfg).mp hf
  have hlin :
      ∫⁻ s, (∫⁻ t, ‖g (s, t)‖ₑ ^ p ∂κ s) ∂μ = ∫⁻ z, ‖g z‖ₑ ^ p ∂(μ ⊗ₘ κ) :=
    (Measure.lintegral_compProd (hg.enorm.pow_const p)).symm
  have hfin : ∫⁻ z, ‖g z‖ₑ ^ p ∂(μ ⊗ₘ κ) < ∞ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hpne ENNReal.ofReal_ne_top hgL
  have hgint : AEStronglyMeasurable (fun s => ∫ t, g (s, t) ∂κ s) μ :=
    (hg.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
  have hslice (s : S) : StronglyMeasurable (fun t => g (s, t)) :=
    hg.comp_measurable (measurable_const.prodMk measurable_id)
  have hpoint (s : S) : ‖∫ t, g (s, t) ∂κ s‖ₑ ^ p ≤ ∫⁻ t, ‖g (s, t)‖ₑ ^ p ∂κ s := by
    have h1 : ‖∫ t, g (s, t) ∂κ s‖ₑ ≤
        eLpNorm (fun t => g (s, t)) (ENNReal.ofReal p) (κ s) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm (hslice s).aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using hp)
    refine (ENNReal.rpow_le_rpow h1 hp0.le).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top
      (hslice s).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hnorm : eLpNorm (fun s => ∫ t, f (s, t) ∂κ s) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal p) (μ ⊗ₘ κ) := by
    rw [eLpNorm_congr_ae hcongr, eLpNorm_congr_ae hfg,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hgint,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← hlin]
    exact ENNReal.rpow_le_rpow (lintegral_mono hpoint) (by positivity)
  refine ⟨?_, hnorm.trans_lt hf.eLpNorm_lt_top, hnorm⟩
  have hfinS : ∀ᵐ s ∂μ, ∫⁻ t, ‖g (s, t)‖ₑ ^ p ∂κ s < ∞ :=
    ae_lt_top' ((hg.enorm.pow_const p).lintegral_kernel_prod_right'
      (κ := κ)).aemeasurable (hlin.trans_lt hfin).ne
  filter_upwards [hae, hfinS] with s hs hsfin
  refine (memLp_congr_ae hs).2 ?_
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top
    (hslice s).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hsfin.ne

/-- Integrability is preserved by taking a conditional mean, and holds on almost every fibre. -/
theorem compProd_integrable_mean {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure S) [SFinite μ]
    (κ : Kernel S T) [IsMarkovKernel κ] (f : S × T → E) (hf : Integrable f (μ ⊗ₘ κ)) :
    (∀ᵐ s ∂μ, Integrable (fun t => f (s, t)) (κ s)) ∧
      Integrable (fun s => ∫ t, f (s, t) ∂κ s) μ := by
  have hp : MemLp f (ENNReal.ofReal 1) (μ ⊗ₘ κ) := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using hf
  obtain ⟨h1, h2, _⟩ := compProd_jensen μ κ 1 le_rfl f hp
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using And.intro h1 h2

/-- Conditional integration over a measurable event of the conditioning variable is Fubini. -/
theorem compProd_setIntegral_fst {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure S) [SFinite μ]
    (κ : Kernel S T) [IsMarkovKernel κ] (f : S × T → E) (hf : Integrable f (μ ⊗ₘ κ))
    (s : Set S) (hs : MeasurableSet s) :
    (∫ a in s, (∫ b, f (a, b) ∂κ a) ∂μ) =
      ∫ z in Prod.fst ⁻¹' s, f z ∂(μ ⊗ₘ κ) := by
  classical
  have hs' : MeasurableSet (Prod.fst ⁻¹' s : Set (S × T)) := measurable_fst hs
  rw [← integral_indicator hs, ← integral_indicator hs',
    Measure.integral_compProd (hf.indicator hs')]
  apply integral_congr_ae
  filter_upwards [] with a
  by_cases ha : a ∈ s
  · simp [ha]
  · simp [ha]

end SigmaModel.Tools
