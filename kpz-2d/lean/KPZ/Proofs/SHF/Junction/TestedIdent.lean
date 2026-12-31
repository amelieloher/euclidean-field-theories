module

public import KPZ.Defs.Bridge
public import KPZ.Proofs.Sec08.RemovalRatio.Reweight
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Proposition 3.4 of the SHF paper: the tested measures in terms of the frozen law

For one sample point: if `𝐏^{I∖J₀} = K`, `𝐏^I` is `K` reweighted by `W` and `Ξ = ∫ W dK`, then
`𝐌^{I∖J₀}(Φ) = e^{G^{I∖J₀}} K(Φ)`, `𝐌^I(Φ) = e^{G^{I∖J₀}} K(Φ W)` and `𝐏^I(Φ) = K(Φ W)/Ξ`
(proof of Proposition 3.4, `paper-shf/sections/03-junction.tex`), with the integrals of a bounded
`Φ` written through its positive and negative parts.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

/-- The integral of a bounded function against a finite measure, through its two parts. -/
public theorem integral_eq_parts {ρ : Measure Path} [IsFiniteMeasure ρ] {Φ : Path → ℝ}
    (hΦ : Measurable Φ) {M : ℝ} (hΦM : ∀ X, |Φ X| ≤ M) :
    ∫ X, Φ X ∂ρ = (∫⁻ X, ENNReal.ofReal (Φ X) ∂ρ).toReal -
      (∫⁻ X, ENNReal.ofReal (-Φ X) ∂ρ).toReal := by
  have hi : Integrable Φ ρ :=
    Integrable.of_bound hΦ.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hΦM X)
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi

/-- **The tested measures in terms of the frozen law**, for one sample point. -/
public theorem junction_tested_ident {μI μJ K : Measure Path} [IsProbabilityMeasure K]
    {W : Path → ℝ≥0∞} (hW : Measurable W) {mI mJ : ℝ≥0∞} (hmI0 : mI ≠ 0) (hmIt : mI ≠ ⊤)
    (hmJ0 : mJ ≠ 0) (hmJt : mJ ≠ ⊤) (hK : K = mJ⁻¹ • μJ) (hlaw : reweightedLaw K W = mI⁻¹ • μI)
    (hratio : mI / mJ = ∫⁻ X, W X ∂K) {Φ : Path → ℝ} (hΦ : Measurable Φ) {M : ℝ}
    (hΦM : ∀ X, |Φ X| ≤ M) :
    ∫ X, Φ X ∂μJ = mJ.toReal * ((∫⁻ X, ENNReal.ofReal (Φ X) ∂K).toReal -
      (∫⁻ X, ENNReal.ofReal (-Φ X) ∂K).toReal) ∧
    ∫ X, Φ X ∂μI = mJ.toReal * ((∫⁻ X, ENNReal.ofReal (Φ X) * W X ∂K).toReal -
      (∫⁻ X, ENNReal.ofReal (-Φ X) * W X ∂K).toReal) ∧
    ∫ X, Φ X ∂(mI⁻¹ • μI) = ((∫⁻ X, W X ∂K).toReal)⁻¹ *
      ((∫⁻ X, ENNReal.ofReal (Φ X) * W X ∂K).toReal -
        (∫⁻ X, ENNReal.ofReal (-Φ X) * W X ∂K).toReal) := by
  set Q := ∫⁻ X, W X ∂K with hQdef
  have hQ0 : Q ≠ 0 := by
    rw [← hratio]; exact (ENNReal.div_pos hmI0 hmJt).ne'
  have hQt : Q ≠ ⊤ := by
    rw [← hratio]; exact ENNReal.div_ne_top hmIt hmJ0
  -- `μJ = mJ • K`
  have hμJ : μJ = mJ • K := by
    rw [hK, smul_smul, ENNReal.mul_inv_cancel hmJ0 hmJt, one_smul]
  -- `mI⁻¹ • μI = Q⁻¹ • K.withDensity W` and `μI = mJ • K.withDensity W`
  have hrw : reweightedLaw K W = Q⁻¹ • K.withDensity W := by
    have hne : ¬ (Q = 0 ∨ Q = ⊤) := by
      rintro (h | h)
      · exact hQ0 h
      · exact hQt h
    simp only [reweightedLaw]
    rw [← hQdef]
    simp only [hne, ↓reduceIte]
  have hμI : μI = mJ • K.withDensity W := by
    have h1 : μI = mI • (mI⁻¹ • μI) := by
      rw [smul_smul, ENNReal.mul_inv_cancel hmI0 hmIt, one_smul]
    have hc : mI * (mI / mJ)⁻¹ = mJ := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hmI0) (Or.inl hmIt), inv_inv, ← mul_assoc,
        ENNReal.mul_inv_cancel hmI0 hmIt, one_mul]
    rw [h1, ← hlaw, hrw, smul_smul, ← hratio, hc]
  have hfin : IsFiniteMeasure (K.withDensity W) := isFiniteMeasure_withDensity hQt
  have hparts (f : Path → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ X, f X ∂K.withDensity W = ∫⁻ X, f X * W X ∂K := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hW hf]
    exact lintegral_congr fun X => mul_comm _ _
  have hD : ∫ X, Φ X ∂K.withDensity W = (∫⁻ X, ENNReal.ofReal (Φ X) * W X ∂K).toReal -
      (∫⁻ X, ENNReal.ofReal (-Φ X) * W X ∂K).toReal := by
    have hp1 : ∫⁻ X, ENNReal.ofReal (Φ X) ∂K.withDensity W =
        ∫⁻ X, ENNReal.ofReal (Φ X) * W X ∂K := hparts _ hΦ.ennreal_ofReal
    have hp2 : ∫⁻ X, ENNReal.ofReal (-Φ X) ∂K.withDensity W =
        ∫⁻ X, ENNReal.ofReal (-Φ X) * W X ∂K := hparts _ hΦ.neg.ennreal_ofReal
    rw [integral_eq_parts hΦ hΦM, hp1, hp2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hμJ, integral_smul_measure, integral_eq_parts hΦ hΦM, smul_eq_mul]
  · rw [hμI, integral_smul_measure, hD, smul_eq_mul]
  · rw [← hlaw, hrw, integral_smul_measure, hD, smul_eq_mul, ENNReal.toReal_inv]

end KPZ.SHF
