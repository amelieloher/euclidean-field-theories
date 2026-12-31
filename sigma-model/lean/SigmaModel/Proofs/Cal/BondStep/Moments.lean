module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Lp bounds for CalBondStep, P2:L4850–4858.
The conditional integration lemma avoids selection of a measurable family of couplings.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalBondStep

theorem lp_mono_bound {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure Ω} {p : ℝ≥0}
    {f : Ω → E} {g : Ω → F} (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g (p : ℝ≥0∞) μ) (hle : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖g z‖) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ euclidLp μ p g :=
  ⟨hg.mono hf hle, ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf hle)⟩

theorem lp_map {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} {p : ℝ≥0} {f : Ω → Ξ} {g : Ξ → E}
    (hf : Measurable f) (hg : Measurable g) :
    euclidLp (μ.map f) p g = euclidLp μ p (g ∘ f) :=
  congrArg ENNReal.toReal (eLpNorm_map_measure hg.aestronglyMeasurable hf.aemeasurable)

theorem lp_add_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) {f g : Ω → E}
    (hf : MemLp f (p : ℝ≥0∞) μ) (hg : MemLp g (p : ℝ≥0∞) μ) :
    euclidLp μ p (fun z => f z + g z) ≤ euclidLp μ p f + euclidLp μ p g := by
  have h := eLpNorm_add_le (f := f) (g := g) (μ := μ)
    (show (1 : ℝ≥0∞) ≤ p by exact_mod_cast hp)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h
  change euclidLp μ p (f + g) ≤ _
  simpa only [euclidLp, ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using h'

theorem lp_bound_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}
    (hp : 0 < p) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) :
    (MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ C) ↔
      (∫⁻ z, ‖f z‖ₑ ^ (p : ℝ) ∂μ) ≤ ENNReal.ofReal (C ^ (p : ℝ)) := by
  have hp' : (0 : ℝ) < p := hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have he := eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.coe_ne_top hf
  rw [ENNReal.coe_toReal] at he
  have hb : eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal C ↔
      (∫⁻ z, ‖f z‖ₑ ^ (p : ℝ) ∂μ) ≤ ENNReal.ofReal (C ^ (p : ℝ)) := by
    rw [← ENNReal.rpow_le_rpow_iff hp', he, ← ENNReal.ofReal_rpow_of_nonneg hC hp'.le]
    simp only [one_div, ENNReal.rpow_inv_rpow hp'.ne']
  rw [← hb]
  constructor
  · rintro ⟨hm, hn⟩
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hn
  · intro hn
    exact ⟨memLp_iff.mpr (hn.trans_lt ENNReal.ofReal_lt_top),
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hC)⟩

/-- A uniform conditional Lp bound gives the same bound after composing with a probability. -/
theorem lp_compProd {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {K : Kernel Ω Ξ} [IsSFiniteKernel K]
    {p : ℝ≥0} (hp : 0 < p) {f : Ω × Ξ → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ V ∂ν, MemLp (fun q => f (V,q)) (p : ℝ≥0∞) (K V) ∧
      euclidLp (K V) p (fun q => f (V,q)) ≤ C) :
    MemLp f (p : ℝ≥0∞) (ν ⊗ₘ K) ∧ euclidLp (ν ⊗ₘ K) p f ≤ C := by
  apply (lp_bound_iff hp hf.aestronglyMeasurable hC).mpr
  rw [Measure.lintegral_compProd (by fun_prop)]
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal (C ^ (p : ℝ)) ∂ν := by
      refine lintegral_mono_ae (h.mono fun V hV => ?_)
      exact (lp_bound_iff hp (hf.comp measurable_prodMk_left).aestronglyMeasurable hC).mp hV
    _ = _ := by simp

/-- Exponential decay of the first moment of a bounded variable controls every finite order
at inverse square-root scale. The strength threshold is independent of the order. -/
theorem bounded_exp_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p) {f : Ω → ℝ}
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf2 : ∀ z, f z ≤ 2)
    {B c b : ℝ} (hB : 0 < B) (hc : 0 < c) (hb : 1 ≤ b)
    (h : euclidLp μ 1 f ≤ B * Real.exp (-c*b)) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ (2*B^(1/(p : ℝ))*(p : ℝ)/c) / Real.sqrt b := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le (show (1 : ℝ) ≤ p from hp)
  have hp1 : (1 : ℝ) ≤ p := hp
  have hM : MemLp f 1 μ := MemLp.of_bound hf.aestronglyMeasurable 2
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hf0 z)]; exact hf2 z)
  have h1 : ∫⁻ z, ‖f z‖ₑ ∂μ ≤ ENNReal.ofReal (B * Real.exp (-c*b)) := by
    rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
      ← ENNReal.ofReal_toReal hM.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal h
  have hpow : (∫⁻ z, ‖f z‖ₑ ^ (p : ℝ) ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p : ℝ) * (B * Real.exp (-c*b))) := by
    have hPt (z : Ω) : ‖f z‖ₑ ^ (p : ℝ) ≤ ENNReal.ofReal ((2 : ℝ) ^ (p : ℝ)) * ‖f z‖ₑ := by
      rw [Real.enorm_of_nonneg (hf0 z), ENNReal.ofReal_rpow_of_nonneg (hf0 z) hp0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [← sub_add_cancel (p : ℝ) 1, Real.rpow_add_of_nonneg (hf0 z)
        (sub_nonneg.mpr hp1) zero_le_one, Real.rpow_one, sub_add_cancel]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (hf0 z) (hf2 z)
        (sub_nonneg.mpr hp1)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
        (hf0 z)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl h1
  let R : ℝ := 2*B^(1/(p : ℝ))*Real.exp (-(c/(p : ℝ))*b)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have he : R ^ (p : ℝ) = (2 : ℝ) ^ (p : ℝ) * (B * Real.exp (-c*b)) := by
    dsimp [R]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hB.le, one_div_mul_cancel hp0.ne', Real.rpow_one, ← Real.exp_mul, mul_assoc]
    congr 2
    field_simp
  have hbound := (lp_bound_iff (show 0 < p from hp0) hf.aestronglyMeasurable hR).mpr
    (he ▸ hpow : _ ≤ ENNReal.ofReal (R ^ (p : ℝ)))
  refine ⟨hbound.1, hbound.2.trans ?_⟩
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsb : Real.sqrt b ≤ b := by nlinarith [Real.sq_sqrt hb0.le]
  have hc' : 0 < c/(p : ℝ) := div_pos hc hp0
  have hexp : Real.exp (-(c/(p : ℝ))*b) ≤ (c/(p : ℝ)*Real.sqrt b)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    apply inv_anti₀ (mul_pos hc' hs)
    have hle := Real.add_one_le_exp (c/(p : ℝ)*b)
    linarith [mul_le_mul_of_nonneg_left hsb hc'.le]
  refine (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2*B^(1/(p : ℝ)))).trans_eq ?_
  field_simp

end SigmaModel.CalBondStep
