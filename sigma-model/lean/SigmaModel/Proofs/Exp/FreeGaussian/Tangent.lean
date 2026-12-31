module

public import SigmaModel.Proofs.Obs.Gaussian.TangentIntegral

/-! # Scalar-valued tangent integral for FreeGaussianIntegral (L1117–L1124, L1499). -/

public section

open MeasureTheory Matrix
open scoped Matrix Kronecker

namespace SigmaModel.FreeGaussian

theorem tangentIntegral_RCLike {𝕜 : Type} [RCLike 𝕜] {ι ρ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (n : ℕ) (T : ι → Sph n) (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (F : ρ → Amb n)
    (b : ℝ) (φ : (ι → Amb n) → 𝕜) (hC : C.PosDef) (hD : (Dᵀ * D).PosDef)
    (hb : 0 < b) (hm : Measurable φ) (hφ : ∃ B, ∀ z, ‖φ z‖ ≤ B) :
    let μ := tangentMean D C T F
    let ν := Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
    let lhs := fun z : TangentFields T =>
      Real.exp (-b * (∑ r, ‖affineField D F (fun x => (z x : Amb n)) r‖ ^ 2) / 2) •
        φ (fun x => (z x : Amb n))
    let rhs := fun Z : ι × Fin n → ℝ => Real.exp (b *
      (fieldForm (tangentError D C T) (tangentSample T μ (√b)⁻¹ Z) -
        fieldForm (tangentError D C T) μ) / 2) • φ (tangentSample T μ (√b)⁻¹ Z)
    ∫ z, lhs z =
      ((2 * Real.pi / b) ^ (((n : ℝ) - 1) * Fintype.card ι / 2) *
        C.det ^ (((n : ℝ) - 1) / 2) * √(1 + C * radialError C T).det *
        Real.exp (-b * (∑ r, ‖affineField D F μ r‖ ^ 2) / 2)) • ∫ Z, rhs Z ∂ν := by
  intro μ ν lhs rhs
  obtain ⟨B, hB⟩ := hφ
  have hnorm := TangentIntegral.proof ι ρ n T D C F b (fun z => ‖φ z‖)
    hC hD hb hm.norm ⟨B, fun z => by simpa using hB z⟩
  have hco : Continuous (fun z : TangentFields T => fun x => (z x : Amb n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hsa : Continuous (tangentSample T μ (√b)⁻¹) := by
    unfold tangentSample
    apply continuous_pi
    intro x
    change Continuous (fun Z : ι × Fin n → ℝ =>
      μ x + (√b)⁻¹ • tangL (T x : Amb n) (WithLp.toLp 2 fun i => Z (x, i)))
    fun_prop
  have hl : Integrable lhs := by
    apply (integrable_norm_iff (show Measurable lhs by unfold lhs affineField; fun_prop
      ).aestronglyMeasurable).mp
    simpa only [lhs, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hnorm.2.1
  have hr : Integrable rhs ν := by
    have hform : Continuous (fieldForm (tangentError D C T)) := by
      unfold fieldForm
      fun_prop
    have hm' : Measurable rhs := by
      unfold rhs
      exact (Real.continuous_exp.comp ((continuous_const.mul
        ((hform.comp hsa).sub continuous_const)).div_const 2)).measurable.smul
        (hm.comp hsa.measurable)
    apply (integrable_norm_iff hm'.aestronglyMeasurable).mp
    simpa only [rhs, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm] using
      hnorm.2.2.1
  let k := (2 * Real.pi / b) ^ (((n : ℝ) - 1) * Fintype.card ι / 2) *
    C.det ^ (((n : ℝ) - 1) / 2) * √(1 + C * radialError C T).det *
    Real.exp (-b * (∑ r, ‖affineField D F μ r‖ ^ 2) / 2)
  have hreal (L : 𝕜 →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      L (∫ z, lhs z) = L (k • ∫ Z, rhs Z ∂ν) := by
    rw [← L.integral_comp_comm hl, map_smul, ← L.integral_comp_comm hr]
    have h := (TangentIntegral.proof ι ρ n T D C F b (fun z => L (φ z)) hC hD hb
      (L.continuous.measurable.comp hm) ⟨B, fun z => (hL _).trans (hB z)⟩).2.2.2
    simp only [lhs, rhs, k, map_smul, smul_eq_mul] at *
    simpa only [mul_comm] using h
  apply RCLike.ext
  · exact hreal RCLike.reCLM RCLike.abs_re_le_norm
  · exact hreal RCLike.imCLM RCLike.abs_im_le_norm

end SigmaModel.FreeGaussian
