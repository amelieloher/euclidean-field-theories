module

public import SigmaModel.Defs.Compact.Law
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Supports of the compact and omitted laws (P2:L3581–3589)

Packet helpers of `GradProjectionOmissions`: the supports of the compact law and of an omitted
law, and the integration of a bound by weighted block averages.
-/

public section

open MeasureTheory Set SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.GradProjectionOmissions

variable {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ) (U : Config (Site R R) n → ℝ)

/-- The compact law is carried by the chart. -/
theorem ae_compactLaw_chart : ∀ᵐ q ∂compactLaw t b U, q ∈ chart t.τ := by
  have hm : MeasurableSet (chart t.τ : Set (Config (Site R R) n)) :=
    (CompactLaws.isOpen_chart _).measurableSet
  rw [ae_iff]
  change compactLaw t b U (chart t.τ)ᶜ = 0
  rw [compactLaw, withDensity_apply _ hm.compl]
  refine setLIntegral_eq_zero hm.compl fun q hq => ?_
  have h0 : compactWeight t b U q = 0 := by
    unfold compactWeight
    exact ite_eq_right hq
  simp [h0]

/-- An omitted law is carried by the chart below the energy cutoff. -/
theorem ae_omittedLaw (D : Finset (Site R R)) :
    ∀ᵐ q ∂omittedLaw t b U D, q ∈ chart t.τ ∧ Ecut t.rate q < 8 * t.T := by
  have hm : MeasurableSet
      {q : Config (Site R R) n | q ∈ chart t.τ ∧ Ecut t.rate q < 8 * t.T} :=
    ((CompactLaws.isOpen_chart _).inter (CompactLaws.isOpen_ecut_lt _ _)).measurableSet
  rw [ae_iff]
  change omittedLaw t b U D
    {q : Config (Site R R) n | q ∈ chart t.τ ∧ Ecut t.rate q < 8 * t.T}ᶜ = 0
  rw [omittedLaw, withDensity_apply _ hm.compl]
  refine setLIntegral_eq_zero hm.compl fun q hq => ?_
  have h0 : omittedWeight t b U D q = 0 := by
    unfold omittedWeight
    exact ite_eq_right hq
  simp [h0]

/-- A test bounded by weighted block averages integrates to at most the weighted integrals of
the blocks. -/
theorem integral_le_of_blocks {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι] (ν : Measure α) (π : α → Measure β) (f : α → ℝ) (hf : Measurable f)
    (hf0 : ∀ a, 0 ≤ f a) (G : ι → α → β → ℝ) (hG0 : ∀ y a q, 0 ≤ G y a q)
    (κ M : ι → ℝ) (hκ : ∀ y, 0 ≤ κ y) (hM : ∀ y, 0 ≤ M y) {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ᵐ a ∂ν, f a ≤ K * ∑ y, κ y * ∫ q, G y a q ∂π a)
    (haem : ∀ y, AEMeasurable (fun a => ∫⁻ q, ENNReal.ofReal (G y a q) ∂π a) ν)
    (hint : ∀ y, ∫⁻ a, ∫⁻ q, ENNReal.ofReal (G y a q) ∂π a ∂ν ≤ ENNReal.ofReal (M y)) :
    ∫ a, f a ∂ν ≤ K * ∑ y, κ y * M y := by
  have h0 : 0 ≤ K * ∑ y, κ y * M y :=
    mul_nonneg hK (Finset.sum_nonneg fun y _ => mul_nonneg (hκ y) (hM y))
  have h1 : ∫⁻ a, ENNReal.ofReal (f a) ∂ν ≤
      ∫⁻ a, ENNReal.ofReal K * ∑ y, ENNReal.ofReal (κ y) *
        ∫⁻ q, ENNReal.ofReal (G y a q) ∂π a ∂ν := by
    refine lintegral_mono_ae (hle.mono fun a ha => ?_)
    refine (ENNReal.ofReal_le_ofReal ha).trans ?_
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_sum_of_nonneg fun y _ =>
      mul_nonneg (hκ y) (integral_nonneg fun q => hG0 y a q)]
    refine mul_le_mul_right (Finset.sum_le_sum fun y _ => ?_) _
    rw [ENNReal.ofReal_mul (hκ y)]
    refine mul_le_mul_right ?_ _
    by_cases hi : Integrable (G y a) (π a)
    · exact (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (hG0 y a))).le
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  have h2 : ∫⁻ a, ENNReal.ofReal (f a) ∂ν ≤ ENNReal.ofReal (K * ∑ y, κ y * M y) := by
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ fun y _ => (haem y).const_mul _, ENNReal.ofReal_mul hK,
      ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hκ y) (hM y)]
    refine mul_le_mul_right (Finset.sum_le_sum fun y _ => ?_) _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (hκ y)]
    exact mul_le_mul_right (hint y) _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
    hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal h0 h2

end SigmaModel.GradProjectionOmissions
