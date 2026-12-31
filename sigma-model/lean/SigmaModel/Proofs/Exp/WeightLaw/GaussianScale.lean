module

public import SigmaModel.Proofs.Exp.TransferBound.DensityLaw
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! The normalization of the common-coordinate density at its centre (L7085). -/

public section

namespace SigmaModel.WeightLaw

open MeasureTheory Matrix Bg DensityTransferBound
open scoped Matrix

/-- Recover the explicit normalizing constant from the two density formulas. -/
theorem gaussianScale_formula (d : ℕ) (g : ℝ) (hg : 0 < g) :
    gaussianScale d g = (√((g^2)^d) * (2*Real.pi)^((d:ℝ)/2))⁻¹ := by
  classical
  let G : Matrix (Fin d) (Fin d) ℝ := 1
  let S := (g^2) • G
  have hG : G.PosDef := Matrix.PosDef.one
  have hS : S.PosDef := hG.smul (pow_pos hg 2)
  let f := fun v : Fin d → ℝ =>
    ENNReal.ofReal (gaussianScale (Fintype.card (Fin d)) g *
      Real.exp (-(1/2:ℝ)*(Real.log G.det+
        (g⁻¹ • (v-0)) ⬝ᵥ (G⁻¹ *ᵥ (g⁻¹ • (v-0))))))
  let h := fun v : Fin d → ℝ =>
    ENNReal.ofReal ((Real.sqrt S.det*(2*Real.pi)^((Fintype.card (Fin d):ℝ)/2))⁻¹ *
      Real.exp (-((v-0) ⬝ᵥ (S⁻¹ *ᵥ (v-0)))/2))
  have he : volume.withDensity f = volume.withDensity h :=
    (scaled_gaussian_density G hG 0 g hg).symm.trans (GaussianDensity.proof 0 S hS)
  have hf : Continuous f := by
    unfold f
    apply ENNReal.continuous_ofReal.comp
    unfold dotProduct Matrix.mulVec
    fun_prop
  have hh : Continuous h := by
    unfold h
    apply ENNReal.continuous_ofReal.comp
    unfold dotProduct Matrix.mulVec
    fun_prop
  have hae := (withDensity_eq_iff_of_sigmaFinite hf.measurable.aemeasurable
    hh.measurable.aemeasurable).mp he
  have h0 := congrFun (Measure.eq_of_ae_eq hae hf hh) (0 : Fin d → ℝ)
  simp only [f,h,sub_zero,smul_zero,Matrix.mulVec_zero,dotProduct_zero,add_zero,
    G,Matrix.det_one,Real.log_one,mul_zero,Real.exp_zero,mul_one,Fintype.card_fin] at h0
  have hNum : 0 ≤ (√S.det*(2*Real.pi)^((d:ℝ)/2))⁻¹ := by positivity
  have hEq := congrArg ENNReal.toReal h0
  simp only [neg_zero,zero_div,Real.exp_zero,mul_one,
    ENNReal.toReal_ofReal (gaussianScale_pos d hg).le,ENNReal.toReal_ofReal hNum] at hEq
  simpa [S,G,Matrix.det_smul] using hEq

theorem gaussianScale_antitone_fixed (d : ℕ) {g₀ g : ℝ} (h₀ : 0 < g₀) (h : g₀ ≤ g) :
    gaussianScale d g ≤ gaussianScale d g₀ := by
  rw [gaussianScale_formula d g (h₀.trans_le h),gaussianScale_formula d g₀ h₀]
  apply inv_anti₀ (by positivity)
  gcongr

end SigmaModel.WeightLaw
