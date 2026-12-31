module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import SigmaModel.Proofs.Prob.Entropy.Density

/-!
# Entropy of mixtures of a common density

The two applications of Jensen at P2:L5870–5874.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapCutJensen

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

private theorem mixture_bounds (σ : Measure B) [IsProbabilityMeasure σ]
    {k : A × B → ℝ} (hk : Measurable k) {a b : ℝ}
    (hb : ∀ z, a ≤ k z ∧ k z ≤ b) (x : A) :
    a ≤ (∫ y, k (x, y) ∂σ) ∧ (∫ y, k (x, y) ∂σ) ≤ b := by
  have hi := ProbEntropy.integrable_between σ (hk.comp measurable_prodMk_left)
    (fun y => hb (x, y))
  exact ⟨by simpa using integral_mono (integrable_const a) hi (fun y => (hb (x, y)).1),
    by simpa using integral_mono hi (integrable_const b) (fun y => (hb (x, y)).2)⟩

private theorem mixture_map_fst (ρ : Measure A) [SFinite ρ]
    (σ : Measure B) [IsProbabilityMeasure σ] {k : A × B → ℝ}
    (hk : Measurable k) {a b : ℝ} (ha : 0 ≤ a) (hb : ∀ z, a ≤ k z ∧ k z ≤ b) :
    ((ρ.prod σ).withDensity (fun z => ENNReal.ofReal (k z))).map Prod.fst =
      ρ.withDensity (fun x => ENNReal.ofReal (∫ y, k (x, y) ∂σ)) := by
  have hp : Measurable fun x => ∫ y, k (x, y) ∂σ :=
    hk.stronglyMeasurable.integral_prod_right'.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable (fun z : A × B => f z.1) := hf.comp measurable_fst
  rw [lintegral_map hf measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hk.ennreal_ofReal hf',
    lintegral_withDensity_eq_lintegral_mul _ hp.ennreal_ofReal hf]
  have hF : Measurable (fun z : A × B => ENNReal.ofReal (k z) * f z.1) :=
    hk.ennreal_ofReal.mul (hf.comp measurable_fst)
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hx : Measurable (fun y => k (x, y)) := hk.comp measurable_prodMk_left
  change (∫⁻ y, ENNReal.ofReal (k (x, y)) * f x ∂σ) = _
  have hi := ProbEntropy.integrable_between σ hx fun y => hb (x, y)
  rw [lintegral_mul_const'' _ hx.ennreal_ofReal.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => ha.trans (hb (x, y)).1)]

private theorem integral_density {D : Type*} [MeasurableSpace D] (ρ : Measure D)
    {f : D → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (g : D → ℝ) :
    (∫ x, g x ∂ρ.withDensity (fun x => ENNReal.ofReal (f x))) =
      ∫ x, f x * g x ∂ρ := by
  change (∫ x, g x ∂ρ.withDensity (fun x => (Real.toNNReal (f x) : ℝ≥0∞))) = _
  have hF : Measurable (fun x => Real.toNNReal (f x)) := measurable_real_toNNReal.comp hf
  rw [integral_withDensity_eq_integral_smul hF]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hf₀ x), smul_eq_mul])

private theorem integral_mul_log_mixture_le (ρ : Measure A) [IsFiniteMeasure ρ]
    (σ : Measure B) [IsProbabilityMeasure σ] {k : A × B → ℝ}
    (hk : Measurable k) {a b : ℝ} (ha : 0 < a) (hb : ∀ z, a ≤ k z ∧ k z ≤ b) :
    (∫ x, (∫ y, k (x, y) ∂σ) * Real.log (∫ y, k (x, y) ∂σ) ∂ρ) ≤
      ∫ z, k z * Real.log (k z) ∂ρ.prod σ := by
  let M := max |Real.log a| |Real.log b|
  have hlog (x : ℝ) (hx : a ≤ x ∧ x ≤ b) : |Real.log x| ≤ M :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (Real.log_le_log ha hx.1)),
      (Real.log_le_log (ha.trans_le hx.1) hx.2).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  have hmul (x : ℝ) (hx : a ≤ x ∧ x ≤ b) : |x * Real.log x| ≤ b * M := by
    rw [abs_mul, abs_of_nonneg (ha.le.trans hx.1)]
    exact mul_le_mul hx.2 (hlog x hx) (abs_nonneg _) (ha.le.trans (hx.1.trans hx.2))
  have hI : Integrable (fun z => k z * Real.log (k z)) (ρ.prod σ) :=
    EntropyKL.integrable_bounded _ (hk.mul hk.log) fun z => hmul _ (hb z)
  have hp : Measurable fun x => ∫ y, k (x, y) ∂σ :=
    hk.stronglyMeasurable.integral_prod_right'.measurable
  rw [integral_prod _ hI]
  apply integral_mono
  · exact EntropyKL.integrable_bounded _ (hp.mul hp.log) fun x =>
      hmul _ (mixture_bounds σ hk hb x)
  · exact hI.integral_prod_left
  intro x
  have hx : Measurable (fun y => k (x, y)) := hk.comp measurable_prodMk_left
  exact Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
    isClosed_Ici (ae_of_all _ fun y => ha.le.trans (hb (x, y)).1)
    (ProbEntropy.integrable_between σ hx fun y => hb (x, y))
    (EntropyKL.integrable_bounded _ (hx.mul hx.log) fun y => hmul _ (hb (x, y)))

private theorem integral_log_le_log_mixture (μ : Measure A) [IsFiniteMeasure μ]
    (τ : Measure B) [IsProbabilityMeasure τ] {k : A × B → ℝ}
    (hk : Measurable k) {a b : ℝ} (ha : 0 < a) (hb : ∀ z, a ≤ k z ∧ k z ≤ b) :
    (∫ z, Real.log (k z) ∂μ.prod τ) ≤ ∫ x, Real.log (∫ y, k (x, y) ∂τ) ∂μ := by
  have hI := ProbEntropy.integrable_log_between (μ.prod τ) ha hk hb
  rw [integral_prod _ hI]
  refine integral_mono hI.integral_prod_left ?_ ?_
  · exact ProbEntropy.integrable_log_between μ ha
      hk.stronglyMeasurable.integral_prod_right'.measurable (mixture_bounds τ hk hb)
  intro x
  have hx : Measurable (fun y => k (x, y)) := hk.comp measurable_prodMk_left
  exact (strictConcaveOn_log_Ioi.concaveOn.subset
    (show Set.Ici a ⊆ Set.Ioi 0 from fun _ hx => ha.trans_le hx) (convex_Ici a)).le_map_integral
      (Real.continuousOn_log.mono fun _ hx => (ha.trans_le hx).ne')
      isClosed_Ici (ae_of_all _ fun y => (hb (x, y)).1)
      (ProbEntropy.integrable_between τ hx fun y => hb (x, y))
      (ProbEntropy.integrable_log_between τ ha hx fun y => hb (x, y))

/-- For two mixtures of the same bounded positive density, the entropy of their first
marginals is controlled by testing the joint law and the product of the opposite marginals
against the logarithm of the density. -/
theorem klDiv_fst_le_log_density (ρ : Measure A) [IsFiniteMeasure ρ]
    (σ τ : Measure B) [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (π π' : Measure (A × B)) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    {k : A × B → ℝ} (hk : Measurable k) {a b : ℝ} (ha : 0 < a)
    (hb : ∀ z, a ≤ k z ∧ k z ≤ b)
    (hπ : π = (ρ.prod σ).withDensity (fun z => ENNReal.ofReal (k z)))
    (hπ' : π' = (ρ.prod τ).withDensity (fun z => ENNReal.ofReal (k z))) :
    klDiv (π.map Prod.fst) (π'.map Prod.fst) ≤ ENNReal.ofReal
      ((∫ z, Real.log (k z) ∂π) - ∫ z, Real.log (k z) ∂(π.map Prod.fst).prod τ) := by
  let p (x : A) := ∫ y, k (x, y) ∂σ
  let q (x : A) := ∫ y, k (x, y) ∂τ
  let μ := π.map Prod.fst
  let ν := π'.map Prod.fst
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hp : Measurable p := hk.stronglyMeasurable.integral_prod_right'.measurable
  have hq : Measurable q := hk.stronglyMeasurable.integral_prod_right'.measurable
  have hpq x : a ≤ p x ∧ p x ≤ b ∧ a ≤ q x ∧ q x ≤ b :=
    ⟨(mixture_bounds σ hk hb x).1, (mixture_bounds σ hk hb x).2, mixture_bounds τ hk hb x⟩
  have hμ : μ = ρ.withDensity (fun x => ENNReal.ofReal (p x)) :=
    (congrArg (Measure.map Prod.fst) hπ).trans (mixture_map_fst ρ σ hk ha.le hb)
  have hν : ν = ρ.withDensity (fun x => ENNReal.ofReal (q x)) :=
    (congrArg (Measure.map Prod.fst) hπ').trans (mixture_map_fst ρ τ hk ha.le hb)
  obtain ⟨hfin, hkl⟩ := ProbEntropy.klDiv_positive_densities ρ p q ha hp hq hpq μ ν hμ hν
  have h₁ : (∫ x, Real.log (p x) ∂μ) ≤ ∫ z, Real.log (k z) ∂π := by
    rw [hμ, hπ, integral_density ρ hp (fun x => ha.le.trans (hpq x).1),
      integral_density (ρ.prod σ) hk (fun z => ha.le.trans (hb z).1)]
    exact integral_mul_log_mixture_le ρ σ hk ha hb
  have h₂ : (∫ z, Real.log (k z) ∂μ.prod τ) ≤ ∫ x, Real.log (q x) ∂μ :=
    integral_log_le_log_mixture μ τ hk ha hb
  change klDiv μ ν ≤ _
  rw [← ENNReal.ofReal_toReal hfin, hkl]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub h₁ h₂)

end SigmaModel.GapCutJensen
