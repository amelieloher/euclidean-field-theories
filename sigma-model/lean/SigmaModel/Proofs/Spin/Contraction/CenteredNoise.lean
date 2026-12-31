module

public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals
public import SigmaModel.Proofs.Spin.Contraction.WeightedNoise
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-!
# Uniform site noise moments after tilting

L3445–L3449. A bounded change of law preserves uniform centered site
moments, and the weighted maximum is bounded by the lattice sum.
-/

public section

namespace SigmaModel.SpinContraction

open Bg MeasureTheory
open scoped ENNReal

private theorem norm_pow_mono_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {K : ℝ} (hK : 0 ≤ K) (hle : μ ≤ ENNReal.ofReal K • ν)
    {f : Ω → ℝ} (hf : Integrable f ν) (h₀ : ∀ x, 0 ≤ f x) :
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ K * ∫ z, f z ∂ν := by
  have hi : Integrable f (ENNReal.ofReal K • ν) :=
    hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hi.mono_measure hle, ?_⟩
  refine (integral_mono_measure hle (ae_of_all (ENNReal.ofReal K • ν) h₀) hi).trans_eq ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal hK, smul_eq_mul]

/-- A single site of the centered Gaussian has bounded moments under a dominated law. -/
theorem tilted_centered_site_moment {n : ℕ} (p : ℕ) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
      (P : Matrix I I ℝ) (m : I → ℝ) (μ : Measure (I → ℝ)),
      P.PosSemidef → μ ≤ ENNReal.ofReal B • gaussianCoords m P →
      ∀ j : Fin n → I, (∀ a, P (j a) (j a) ≤ K) →
      let F := fun z => ‖(WithLp.toLp 2 fun a => z (j a) - m (j a) : Amb n)‖
      Integrable (fun z => F z ^ p) μ ∧ (∫ z, F z ^ p ∂μ) ≤ C := by
  obtain ⟨C, hC, hM⟩ := centered_gaussian_marginal_moment (J := Fin n) p hK
  refine ⟨(B + 1) * C, by positivity, ?_⟩
  intro I _ _ P m μ hP hμ j hj F
  let G := fun z : I → ℝ => (1 + ‖(WithLp.toLp 2 fun a => z (j a) : Amb n)‖) ^ p
  obtain ⟨hG, hGI⟩ := hM j P hP hj
  have hF : Continuous F := by
    dsimp only [F]
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (continuous_apply (j a)).sub continuous_const)).norm
  let T := fun z : I → ℝ => m + z
  have hT : Measurable T := measurable_const.add measurable_id
  have hmap : (gaussianCoords 0 P).map T = gaussianCoords m P :=
    Homotopy.gaussian_coords_translate m P
  have hEq (z : I → ℝ) : F (T z) = ‖(WithLp.toLp 2 fun a => z (j a) : Amb n)‖ := by
    dsimp only [F, T]
    congr 1
    ext a
    simp only [Pi.add_apply, add_sub_cancel_left]
  have hFT : Integrable (fun z => F (T z) ^ p) (gaussianCoords 0 P) := by
    refine hG.mono' ((hF.measurable.comp hT).pow_const p).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    change ‖F (T z) ^ p‖ ≤ G z
    have hp₀ : 0 ≤ F (T z) := norm_nonneg _
    rw [Real.norm_of_nonneg (pow_nonneg hp₀ _), hEq]
    exact pow_le_pow_left₀ (norm_nonneg _) (by dsimp [G]; linarith) _
  have hi : Integrable (fun z => F z ^ p) (gaussianCoords m P) := by
    rw [← hmap]
    exact (integrable_map_measure (hF.pow _).aestronglyMeasurable hT.aemeasurable).2 hFT
  have hbound : (∫ z, F z ^ p ∂gaussianCoords m P) ≤ C := by
    have hm : AEStronglyMeasurable (fun z => F z ^ p)
        ((gaussianCoords 0 P).map T) := (hF.pow _).aestronglyMeasurable
    rw [← hmap, integral_map hT.aemeasurable hm]
    refine (integral_mono hFT hG (fun z => ?_)).trans hGI
    rw [hEq]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  obtain ⟨hfi, hfi'⟩ := norm_pow_mono_measure hB hμ hi (fun z => pow_nonneg (norm_nonneg _) _)
  refine ⟨hfi, hfi'.trans ?_⟩
  calc
    _ ≤ B * C := mul_le_mul_of_nonneg_left hbound hB
    _ ≤ _ := by nlinarith only [hC]

end SigmaModel.SpinContraction
