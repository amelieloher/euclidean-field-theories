module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Normalizing the conditional density

The conditional law is obtained by normalizing the density on fibers of
positive finite mass, with a Dirac kernel on the exceptional fibers.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.ConditionalSplitProof

public theorem exists_normalized_kernel {Q X : Type*} [MeasurableSpace Q] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (x₀ : X) {ρ : Q → X → ℝ≥0∞}
    (hρ : Measurable (Function.uncurry ρ)) :
    ∃ κ : Kernel Q X, IsMarkovKernel κ ∧ ∀ q,
      0 < (∫⁻ x, ρ q x ∂μ) → (∫⁻ x, ρ q x ∂μ) < ⊤ →
      κ q = (∫⁻ x, ρ q x ∂μ)⁻¹ • μ.withDensity (ρ q) := by
  let D (q : Q) := ∫⁻ x, ρ q x ∂μ
  have hD : Measurable D := hρ.lintegral_prod_right'
  let S := {q | 0 < D q ∧ D q < ⊤}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hD).inter (measurableSet_lt hD measurable_const)
  let K := (Kernel.const Q μ).withDensity (fun q x => (D q)⁻¹ * ρ q x)
  let κ := Kernel.piecewise hS K (Kernel.const Q (Measure.dirac x₀))
  have hK (q : Q) : K q = (D q)⁻¹ • μ.withDensity (ρ q) := by
    have hsec : Measurable (ρ q) := hρ.comp (measurable_prodMk_left (x := q))
    rw [Kernel.withDensity_apply _ ((hD.inv.comp measurable_fst).mul hρ),
      Kernel.const_apply, ← withDensity_smul _ hsec]
    rfl
  have hgood (q : Q) (hq : q ∈ S) : κ q = (D q)⁻¹ • μ.withDensity (ρ q) := by
    rw [Kernel.piecewise_apply, ite_eq_left hq, hK]
  refine ⟨κ, ⟨fun q => ?_⟩, fun q h₀ hfin => hgood q ⟨h₀, hfin⟩⟩
  by_cases hq : q ∈ S
  · have hq' : 0 < D q ∧ D q < ⊤ := hq
    refine ⟨?_⟩
    rw [hgood q hq, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ENNReal.inv_mul_cancel hq'.1.ne' hq'.2.ne]
  · rw [Kernel.piecewise_apply, ite_eq_right hq, Kernel.const_apply]
    infer_instance

/-- A finite marginal with density (cD) charges only the fibers where (D) can be normalized. -/
private theorem ae_normalization_domain {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    {c D : Q → ℝ≥0∞} (hc : Measurable c) (hD : Measurable D)
    [IsFiniteMeasure (μ.withDensity (fun q => c q * D q))] :
    ∀ᵐ q ∂μ.withDensity (fun q => c q * D q), 0 < D q ∧ D q < ⊤ := by
  have h : Measurable (fun q => c q * D q) := hc.mul hD
  have hfin : (∫⁻ q, c q * D q ∂μ) ≠ ⊤ := by
    rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top _ _
  rw [ae_withDensity_iff h]
  filter_upwards [ae_lt_top h hfin] with q hq hn
  refine ⟨pos_iff_ne_zero.mpr fun hzero => hn (by rw [hzero, mul_zero]), ?_⟩
  refine lt_of_le_of_ne le_top fun htop => hq.ne ?_
  have hcq : c q ≠ 0 := fun hzero => hn (by rw [hzero, zero_mul])
  rw [htop, ENNReal.mul_top hcq]

/-- Recover a conditional probability from the two-position integral formula. -/
public theorem conditional_identity {S Q X : Type*}
    [MeasurableSpace S] [MeasurableSpace Q] [MeasurableSpace X]
    (L : Measure S) (μ : Measure Q) (ν : Measure X) [SFinite ν]
    {later : S → Q} (hlater : Measurable later) {early : S → X} (hearly : Measurable early)
    {c : Q → ℝ≥0∞} (hc : Measurable c) {ρ : Q → X → ℝ≥0∞}
    (hρ : Measurable (Function.uncurry ρ))
    (hL : ∀ (f : X → ℝ≥0∞) (g : Q → ℝ≥0∞), Measurable f → Measurable g →
      (∫⁻ q, f (early q) * g (later q) ∂L) =
        ∫⁻ q, c q * (∫⁻ x, ρ q x * f x ∂ν) * g q ∂μ)
    (κ : Kernel Q X)
    (hκ : ∀ q, 0 < (∫⁻ x, ρ q x ∂ν) → (∫⁻ x, ρ q x ∂ν) < ⊤ →
      κ q = (∫⁻ x, ρ q x ∂ν)⁻¹ • ν.withDensity (ρ q))
    [IsFiniteMeasure L] :
    (L.map later ≪ μ) ∧
    (∀ᵐ q ∂L.map later, 0 < (∫⁻ x, ρ q x ∂ν) ∧ (∫⁻ x, ρ q x ∂ν) < ⊤) ∧
    ∀ (A : Set X) (E : Set Q), MeasurableSet A → MeasurableSet E →
      L {q | later q ∈ E ∧ early q ∈ A} = ∫⁻ q in later ⁻¹' E, κ (later q) A ∂L := by
  let D (q : Q) := ∫⁻ x, ρ q x ∂ν
  have hD : Measurable D := hρ.lintegral_prod_right'
  have hcD : Measurable (fun q => c q * D q) := hc.mul hD
  have hmarg : L.map later = μ.withDensity (fun q => c q * D q) := by
    refine Measure.ext fun E hE => ?_
    let g : Q → ℝ≥0∞ := E.indicator 1
    have hg : Measurable g := measurable_one.indicator hE
    have ht := hL 1 g measurable_one hg
    simp only [Pi.one_apply, one_mul, mul_one] at ht
    rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE, lintegral_map hg hlater,
      lintegral_withDensity_eq_lintegral_mul _ hcD hg]
    exact ht
  have hae : ∀ᵐ q ∂L.map later, 0 < D q ∧ D q < ⊤ := by
    have : IsFiniteMeasure (μ.withDensity (fun q => c q * D q)) := hmarg ▸ inferInstanceAs
      (IsFiniteMeasure (L.map later))
    rw [hmarg]
    exact ae_normalization_domain hc hD
  refine ⟨hmarg.symm ▸ withDensity_absolutelyContinuous _ _, hae, ?_⟩
  intro A E hA hE
  let f : X → ℝ≥0∞ := A.indicator 1
  let g : Q → ℝ≥0∞ := E.indicator 1
  have hf : Measurable f := measurable_one.indicator hA
  have hg : Measurable g := measurable_one.indicator hE
  have hκA := κ.measurable_coe hA
  have htest := hL f g hf hg
  have hleft : (∫⁻ q, f (early q) * g (later q) ∂L) =
      L {q | later q ∈ E ∧ early q ∈ A} := by
    change _ = L (later ⁻¹' E ∩ early ⁻¹' A)
    rw [← lintegral_indicator_one ((hlater hE).inter (hearly hA))]
    apply lintegral_congr
    intro q
    by_cases h₁ : early q ∈ A <;> by_cases h₂ : later q ∈ E <;>
      simp [f, g, h₁, h₂]
  rw [hleft] at htest
  rw [htest, ← lintegral_indicator (hlater hE)]
  have he (q : S) : (later ⁻¹' E).indicator (fun q => κ (later q) A) q =
      κ (later q) A * g (later q) := by
    by_cases hq : later q ∈ E <;> simp [g, hq]
  simp_rw [he]
  have hκg : Measurable (fun q => κ q A * g q) := hκA.mul hg
  rw [← lintegral_map hκg hlater, hmarg,
    lintegral_withDensity_eq_lintegral_mul _ hcD hκg]
  refine lintegral_congr_ae ?_
  rw [hmarg, ae_withDensity_iff hcD] at hae
  filter_upwards [hae] with q hq
  change c q * (∫⁻ x, ρ q x * f x ∂ν) * g q =
    (c q * D q) * (κ q A * g q)
  by_cases hz : c q * D q = 0
  · rw [hz, zero_mul]
    rcases mul_eq_zero.mp hz with hcq | hDq
    · simp [hcq]
    · have hzero := (lintegral_eq_zero_iff (hρ.comp (measurable_prodMk_left (x := q)))).mp hDq
      have hfzero : (∫⁻ x, ρ q x * f x ∂ν) = 0 := by
        rw [← lintegral_zero (μ := ν)]
        exact lintegral_congr_ae (hzero.mono fun x hx => by
          change ρ q x = 0 at hx
          simp only [hx, zero_mul])
      simp [hfzero]
  · obtain ⟨hp, ht⟩ := hq hz
    have hkernel : κ q A = (D q)⁻¹ * (∫⁻ x, ρ q x * f x ∂ν) := by
      rw [hκ q hp ht, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA,
        ← lintegral_indicator hA]
      congr 1
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ A <;> simp [f, hx]
    rw [hkernel]
    calc
      _ = c q * (D q * (D q)⁻¹) * (∫⁻ x, ρ q x * f x ∂ν) * g q := by
        rw [ENNReal.mul_inv_cancel hp.ne' ht.ne, mul_one]
      _ = _ := by ac_rfl

end KPZ.Foundations.ConditionalSplitProof
