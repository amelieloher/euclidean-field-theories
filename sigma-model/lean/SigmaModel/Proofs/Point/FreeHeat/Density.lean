module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Law

/-! Density comparisons for PointFreeMarginal and PointFreeGenerator
(L7400, L7458–L7463; survey §3.3). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FreeHeat

open FormCalc Bg.CostSmooth

/-- Uniform two-sided domination persists under normalization with the squared factor. -/
theorem normalize_le_of_two_sided {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {c : ENNReal} (hc₀ : c ≠ 0) (hcTop : c ≠ ⊤)
    (h₁ : μ ≤ c • ν) (h₂ : ν ≤ c • μ) :
    normalize μ ≤ c ^ 2 • normalize ν := by
  intro s
  have hm := h₂ Set.univ
  rw [Measure.smul_apply, smul_eq_mul] at hm
  have hi := ENNReal.inv_le_inv.mpr hm
  rw [ENNReal.mul_inv (Or.inl hc₀) (Or.inl hcTop)] at hi
  have hi' : (μ Set.univ)⁻¹ ≤ c * (ν Set.univ)⁻¹ := by
    calc
      (μ Set.univ)⁻¹ = c * (c⁻¹ * (μ Set.univ)⁻¹) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc₀ hcTop, one_mul]
      _ ≤ c * (ν Set.univ)⁻¹ := mul_le_mul' le_rfl hi
  have hs := h₁ s
  simp only [Measure.smul_apply, smul_eq_mul] at hs
  simp only [normalize, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ (c * (ν Set.univ)⁻¹) * (c * ν s) := mul_le_mul' hi' hs
    _ = _ := by rw [pow_two]; ac_rfl

/-- A normalized exponential law has the smooth potential shifted by its log partition. -/
theorem normalize_expLaw_eq {ι : Type} [Fintype ι] {n : ℕ}
    (hn : 0 < n) (U : (ι → Amb n) → ℝ) (hU : Continuous U) :
    normalize (expLaw U) = expLaw (normalizedPotential U) := by
  have hp := partition_pos hn hU
  rw [normalize, expLaw_mass hn hU, ← ENNReal.ofReal_inv_of_pos hp]
  unfold normalizedPotential expLaw
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext q
  change ENNReal.ofReal (partition U)⁻¹ * ENNReal.ofReal (Real.exp (-U (ambient q))) =
    ENNReal.ofReal (Real.exp (-(U (ambient q) + Real.log (partition U))))
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), neg_add, Real.exp_add, Real.exp_neg]
  rw [Real.exp_neg, Real.exp_log hp, mul_comm]

/-- Exponential laws differing in potential by at most B admit a common density factor. -/
theorem expLaw_le_of_abs_sub_le {ι : Type} [Fintype ι] {n : ℕ}
    {U V : (ι → Amb n) → ℝ} {B : ℝ}
    (h : ∀ q : Config ι n, |U (ambient q) - V (ambient q)| ≤ B) :
    expLaw U ≤ ENNReal.ofReal (Real.exp B) • expLaw V := by
  unfold expLaw
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine Filter.Eventually.of_forall fun q => ?_
  change ENNReal.ofReal (Real.exp (-U (ambient q))) ≤
    ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (-V (ambient q)))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h q)).1]))

end SigmaModel.FreeHeat

