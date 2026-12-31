module

public import SigmaModel.Proofs.Entropy.Exterior.ProductDensity
public import SigmaModel.Proofs.Entropy.Exterior.NormalizedDensity
public import SigmaModel.Proofs.Entropy.Exterior.Oscillation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Proof of EntropyExteriorProductRatio, P2:L5319–5324. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private theorem exp_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (E : X → ℝ)
    (hi : Integrable (fun x => Real.exp (-E x)) μ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-E x)) ∂μ) ≠ 0 ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (-E x)) ∂μ) ≠ ∞ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  exact ⟨by simpa using integral_exp_pos hi, ENNReal.ofReal_ne_top⟩

private theorem product_oscillation {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (E : (∀ i, X i) → ℝ) (anchor : ∀ i, X i) (a : I → ℝ)
    (h : ∀ i z x y,
      |(E (Function.update z i x) - E (Function.update z i y)) -
        (E (Function.update anchor i x) - E (Function.update anchor i y))| ≤ a i) :
    ∀ z t, |(E z - ∑ i, E (Function.update anchor i (z i))) -
      (E t - ∑ i, E (Function.update anchor i (t i)))| ≤ ∑ i, a i := by
  apply EntropyExterior.oscillation_of_update
  intro i z x y
  have he : (∑ j, E (Function.update anchor j (Function.update z i x j))) -
      (∑ j, E (Function.update anchor j (Function.update z i y j))) =
      E (Function.update anchor i x) - E (Function.update anchor i y) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  convert h i z x y using 1
  congr 1
  linarith

theorem EntropyExteriorProductRatio.proof : EntropyExteriorProductRatio.Stmt := by
  intro I _ _ X _ base _ E anchor a hE _ hi hi' hosc
  let e (i : I) (x : X i) := E (Function.update anchor i x)
  let B (z : ∀ i, X i) := ∑ i, e i (z i)
  let d (i : I) (x : X i) := ENNReal.ofReal (Real.exp (-e i x))
  let f (z : ∀ i, X i) := ENNReal.ofReal (Real.exp (-E z))
  let g (z : ∀ i, X i) := ENNReal.ofReal (Real.exp (-B z))
  let μ := Measure.pi base
  have hd (i : I) : Measurable (d i) :=
    (hE.comp (measurable_update anchor)).neg.exp.ennreal_ofReal
  have hf : Measurable f := hE.neg.exp.ennreal_ofReal
  have hg' (z : ∀ i, X i) : g z = ∏ i, d i (z i) := by
    dsimp [g, B, d]
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => (Real.exp_pos _).le
  have hg : Measurable g := by
    rw [show g = (fun z => ∏ i, d i (z i)) from funext hg']
    exact Finset.measurable_prod _ fun i _ => (hd i).comp (measurable_pi_apply i)
  have hm (i : I) := exp_mass (base i) (e i) (hi' i)
  let m (i : I) := (base i).withDensity (d i)
  have hm' (i : I) : m i Set.univ = ∫⁻ x, d i x ∂base i := by
    change ((base i).withDensity (d i)) Set.univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let : ∀ i, IsFiniteMeasure (m i) := fun i => ⟨by rw [hm']; exact lt_top_iff_ne_top.mpr (hm i).2⟩
  have hp : Measure.pi m = μ.withDensity g := by
    rw [show g = (fun z => ∏ i, d i (z i)) from funext hg']
    exact EntropyExterior.pi_withDensity base d hd
  have hnorm : Measure.pi (fun i => normalize (m i)) = normalize (μ.withDensity g) := by
    rw [EntropyExterior.normalize_pi m (fun i => by rw [hm']; exact (hm i).1), hp]
  have hgMass : (∫⁻ z, g z ∂μ) = ∏ i, m i Set.univ := by
    rw [← Measure.pi_univ, hp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hg0 : (∫⁻ z, g z ∂μ) ≠ 0 := by
    rw [hgMass]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [hm']; exact (hm i).1
  have hgt : (∫⁻ z, g z ∂μ) ≠ ∞ := by
    rw [hgMass]
    exact ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
  have hfm := exp_mass μ E hi
  change normalize (μ.withDensity f) ≤ ENNReal.ofReal (Real.exp (∑ i, a i)) •
      Measure.pi (fun i => normalize (m i)) ∧
    Measure.pi (fun i => normalize (m i)) ≤ ENNReal.ofReal (Real.exp (∑ i, a i)) •
      normalize (μ.withDensity f)
  rw [hnorm]
  have ho (z t : ∀ i, X i) : |(E z - B z) - (E t - B t)| ≤ ∑ i, a i :=
    product_oscillation E anchor a hosc z t
  constructor
  · apply EntropyExterior.normalized_density_le μ hf hg _ hfm.1 hfm.2 hg0 hgt
    intro z t
    dsimp [f, g]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    simp only [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (ho z t)).1]
  · apply EntropyExterior.normalized_density_le μ hg hf _ hg0 hgt hfm.1 hfm.2
    intro z t
    dsimp [f, g]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    simp only [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (ho z t)).2]

end SigmaModel
