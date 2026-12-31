module

public import SigmaModel.Defs.FormCalc.Hodge
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Graph and integral Cauchy–Schwarz inequalities used in CostOneExterior (L4815–L4819). -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.CostExterior

open FormCalc

/-- Dual estimate for an orthogonal projection onto a graph. -/
theorem graph_pairing_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : Submodule ℝ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (U V : E) (D : F) (h : WithLp.toLp 2 (V, D) ∈ G) :
    |⟪V, U⟫_ℝ| ≤ ‖minPair G U‖ * Real.sqrt (‖V‖ ^ 2 + ‖D‖ ^ 2) := by
  let P := WithLp.toLp 2 (V, D)
  have he := G.starProjection_inner_eq_zero (WithLp.toLp 2 (U, 0)) P h
  rw [inner_sub_left, sub_eq_zero] at he
  have hh : ⟪WithLp.toLp 2 (U, (0 : F)), P⟫_ℝ = ⟪V, U⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp [P, real_inner_comm]
  rw [hh] at he
  rw [he]
  have hb := norm_inner_le_norm (𝕜 := ℝ) (minPair G U) P
  rw [Real.norm_eq_abs] at hb
  rwa [show ‖P‖ = Real.sqrt (‖V‖ ^ 2 + ‖D‖ ^ 2) by
    rw [← Real.sqrt_sq (norm_nonneg P), WithLp.prod_norm_sq_eq_of_L2]; rfl] at hb

/-- An integrable nonnegative function has a square integrable square root. -/
theorem sqrt_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
  simpa only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hn _)] using hf

/-- Integral Cauchy–Schwarz in terms of two nonnegative energy densities. -/
theorem integral_pairing_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g P : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hP : ∀ᵐ x ∂μ, |P x| ≤ Real.sqrt (f x) * Real.sqrt (g x))
    (hg₁ : (∫ x, g x ∂μ) ≤ 1) :
    |∫ x, P x ∂μ| ^ 2 ≤ ∫ x, f x ∂μ := by
  have hfm := sqrt_memLp_two hf hf₀
  have hgm := sqrt_memLp_two hg hg₀
  have hi : Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ :=
    hfm.integrable_mul hgm
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
    (f := fun x => Real.sqrt (f x)) (g := fun x => Real.sqrt (g x))
    (.of_forall fun _ => Real.sqrt_nonneg _) (.of_forall fun _ => Real.sqrt_nonneg _)
    (by simpa using hfm) (by simpa using hgm)
  simp only [Real.rpow_two] at hc
  simp_rw [Real.sq_sqrt (hf₀ _), Real.sq_sqrt (hg₀ _)] at hc
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hc
  have hg₂ : Real.sqrt (∫ x, g x ∂μ) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hg₁
  have hb : |∫ x, P x ∂μ| ≤ Real.sqrt (∫ x, f x ∂μ) :=
    abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hi hP).trans
        (hc.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hg₂)))
  have hf₁ : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf₀
  calc
    |∫ x, P x ∂μ| ^ 2 ≤ Real.sqrt (∫ x, f x ∂μ) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt hf₁

/-- A nonnegative a.e. measurable energy with lintegral at most one is integrable. -/
theorem integrable_energy_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : AEMeasurable g μ) (hg₀ : ∀ x, 0 ≤ g x)
    (h : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ 1) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ 1 := by
  have hm := hg.aestronglyMeasurable
  refine ⟨⟨hm, (hasFiniteIntegral_iff_norm _).mpr ?_⟩, ?_⟩
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (hg₀ _)] using h.trans_lt ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hg₀) hm]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

end SigmaModel.CostExterior
