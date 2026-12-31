module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Fourier change of variables for the window in paper lines 3368 and 3375. -/

public noncomputable section

open MeasureTheory FourierTransform
open scoped RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs.W2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem fourierDilate (f : E → ℂ) {L : ℝ} (hL : 0 < L) (q : E) :
    𝓕 (fun x => f (L⁻¹ • x)) q =
      L ^ Module.finrank ℝ E • (𝓕 f) (L • q) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  let F : E → ℂ := fun y => Real.fourierChar (-⟪y, L • q⟫) • f y
  have h (x : E) : ⟪L⁻¹ • x, L • q⟫ = ⟪x, q⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  simp_rw [← h]
  change ∫ x, F (L⁻¹ • x) = L ^ Module.finrank ℝ E • ∫ x, F x
  rw [Measure.integral_comp_inv_smul, abs_of_nonneg (pow_nonneg hL.le _)]

/-- Rotation, dilation and translation of a window in the Fourier convention
`exp(-2π i ⟪x,q⟫)`. For the paper's angular frequency, evaluate at `q/(2π)`. -/
theorem fourierRescaledWindow (f : E → ℂ) (A : E ≃ₗᵢ[ℝ] E) (a q : E)
    {L : ℝ} (hL : 0 < L) :
    𝓕 (fun x => f (L⁻¹ • A (x - a))) q =
      Real.fourierChar (-⟪a, q⟫) • (L ^ Module.finrank ℝ E • (𝓕 f) (L • A q)) := by
  let g : E → ℂ := fun x => f (L⁻¹ • x)
  have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure E) (innerₗ E) (g ∘ A) (-a)) q
  change 𝓕 (fun x => g (A (x + -a))) q =
    Real.fourierChar (⟪-a, q⟫) • (𝓕 (g ∘ A)) q at ht
  simp_rw [← sub_eq_add_neg] at ht
  have hd := fourierDilate f hL (A q)
  change (𝓕 g) (A q) = _ at hd
  rw [inner_neg_left, Real.fourier_comp_linearIsometry, hd] at ht
  exact ht

/-- The uniform rapid-decay bound after rescaling a fixed Schwartz cutoff.
In dimension four the prefactor is the fourth power of the side length. -/
theorem fourierRescaledWindow_decay (f : 𝓢(E, ℂ)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E ≃ₗᵢ[ℝ] E) (a q : E) (L : ℝ), 0 < L →
      (1 + L * ‖q‖) ^ n * ‖𝓕 (fun x => f (L⁻¹ • A (x - a))) q‖ ≤
        L ^ Module.finrank ℝ E * C := by
  set F : 𝓢(E, ℂ) := 𝓕 f
  let C₀ := SchwartzMap.seminorm ℂ 0 0 F
  let Cₙ := SchwartzMap.seminorm ℂ n 0 F
  refine ⟨2 ^ n * (C₀ + Cₙ), by positivity, fun A a q L hL => ?_⟩
  let ξ := L • A q
  have hn : ‖ξ‖ = L * ‖q‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, LinearIsometryEquiv.norm_map]
  have hf : (𝓕 (⇑f)) ξ = F ξ := (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  rw [fourierRescaledWindow (⇑f) A a q hL, Circle.norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hL.le _), ← hn, hf, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL.le _)
  by_cases h : ‖ξ‖ ≤ 1
  · have hh : (1 + ‖ξ‖) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    calc
      _ ≤ 2 ^ n * C₀ := mul_le_mul hh (SchwartzMap.norm_le_seminorm ℂ F ξ)
        (norm_nonneg _) (by positivity)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hh : (1 + ‖ξ‖) ^ n ≤ (2 * ‖ξ‖) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge h]) n
    calc
      _ ≤ (2 * ‖ξ‖) ^ n * ‖F ξ‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ = 2 ^ n * (‖ξ‖ ^ n * ‖F ξ‖) := by rw [mul_pow, mul_assoc]
      _ ≤ 2 ^ n * Cₙ := mul_le_mul_of_nonneg_left (F.norm_pow_mul_le_seminorm ℂ n ξ) (by positivity)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- The weighted `L¹` norm of the transformed cutoff is bounded uniformly in
its centre, rotation and side length `L ≥ 1` (paper line 3379). -/
theorem fourierRescaledWindow_moment (f : 𝓢(E, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : E ≃ₗᵢ[ℝ] E) (a : E) (L : ℝ), 1 ≤ L →
      Integrable (fun q => (1 + ‖q‖ ^ 2) ^ s * ‖𝓕 (fun x => f (L⁻¹ • A (x - a))) q‖) ∧
      (∫ q, (1 + ‖q‖ ^ 2) ^ s * ‖𝓕 (fun x => f (L⁻¹ • A (x - a))) q‖) ≤ B := by
  let F : 𝓢(E, ℂ) := 𝓕 f
  let w (q : E) := (1 + ‖q‖ ^ 2) ^ s
  let g (q : E) := w q * ‖F q‖
  have hw (q : E) : 0 ≤ w q := Real.rpow_nonneg (by positivity) _
  have hg (q : E) : 0 ≤ g q := mul_nonneg (hw q) (norm_nonneg _)
  have htemp : (fun q => (w q : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow E s)
  let H : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun q => (w q : ℂ)) F
  have hgi : Integrable g := by
    apply H.integrable.norm.congr
    refine Filter.Eventually.of_forall fun q => ?_
    change ‖H q‖ = g q
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hw q)]
  refine ⟨∫ q, g q, integral_nonneg hg, fun A a L hL => ?_⟩
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let h (q : E) := w q * ‖𝓕 (fun x => f (L⁻¹ • A (x - a))) q‖
  let G (q : E) := L ^ Module.finrank ℝ E * g (L • A q)
  have hFourier (q : E) : (𝓕 (⇑f)) q = F q :=
    (congrFun (SchwartzMap.fourier_coe f) q).symm
  have hnorm (q : E) : ‖𝓕 (fun x => f (L⁻¹ • A (x - a))) q‖ =
      L ^ Module.finrank ℝ E * ‖F (L • A q)‖ := by
    rw [fourierRescaledWindow (⇑f) A a q hL₀, Circle.norm_smul, norm_smul, hFourier,
      Real.norm_of_nonneg (pow_nonneg hL₀.le _)]
  have hle (q : E) : h q ≤ G q := by
    have hq : ‖q‖ ≤ ‖L • A q‖ := by
      rw [norm_smul, Real.norm_of_nonneg hL₀.le, LinearIsometryEquiv.norm_map]
      exact le_mul_of_one_le_left (norm_nonneg _) hL
    have hW : w q ≤ w (L • A q) :=
      Real.rpow_le_rpow (by positivity) (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hq 2) _) hs
    dsimp only [h, G, g]
    rw [hnorm, mul_left_comm (w q)]
    gcongr
  have hG : Integrable G :=
    (((A.measurePreserving.integrable_comp_emb A.toHomeomorph.measurableEmbedding).mpr
      (hgi.comp_smul hL₀.ne')).const_mul _)
  have hh : Integrable h := by
    apply hG.mono' _ (Filter.Eventually.of_forall fun q => ?_)
    · have hcont : Continuous h := by
        dsimp only [h]
        simp_rw [hnorm]
        unfold w
        fun_prop
      exact hcont.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hw q) (norm_nonneg _))]
      exact hle q
  refine ⟨hh, (integral_mono hh hG hle).trans_eq ?_⟩
  change ∫ q, L ^ Module.finrank ℝ E * g (L • A q) = _
  have hcomp : (∫ q, g (L • A q)) = ∫ y, g (L • y) :=
    A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding (fun y => g (L • y))
  rw [integral_const_mul, hcomp,
    Measure.integral_comp_smul_of_nonneg volume g L (hR := hL₀.le), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL₀.ne'), one_mul]

end Phi44.Proofs.W2
