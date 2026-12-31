module

public import SigmaModel.Proofs.Entropy.KL.Variational
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Pinsker's inequality (P2:L5351, L5763)
Apply Gibbs' variational inequality to scaled centred event indicators and use Hoeffding.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SigmaModel

private theorem event_pinsker {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) (A : Set X) (hA : MeasurableSet A) :
    2 * (μ.real A - ν.real A) ^ 2 ≤ (klDiv μ ν).toReal := by
  let g : X → ℝ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  have hg01 (x : X) : g x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ A <;> simp [g, hx]
  have hgi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable g ρ :=
    Integrable.of_mem_Icc 0 1 hg.aemeasurable (Filter.Eventually.of_forall hg01)
  have gint (ρ : Measure X) [IsProbabilityMeasure ρ] : (∫ x, g x ∂ρ) = ρ.real A := by
    simp [g, integral_indicator hA]
  let t := 4 * (μ.real A - ν.real A)
  let f : X → ℝ := fun x => t * (g x - ν.real A)
  have hf : Measurable f := measurable_const.mul (hg.sub_const _)
  have hM (x : X) : |f x| ≤ |t| * (1 + |ν.real A|) := by
    rw [show f x = t * (g x - ν.real A) by rfl, abs_mul]
    gcongr
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hg01 x).1]; linarith [(hg01 x).2])
  have hsub := hasSubgaussianMGF_of_mem_Icc hg.aemeasurable
    (Filter.Eventually.of_forall hg01 : ∀ᵐ x ∂ν, g x ∈ Icc (0 : ℝ) 1)
  have hmgf := hsub.mgf_le t
  rw [gint ν] at hmgf
  have he : (∫ x, Real.exp (f x) ∂ν) ≤ Real.exp (t ^ 2 / 8) := by
    convert hmgf using 2 <;> norm_num [mgf, f, NNReal.coe_div, NNReal.coe_pow]
    ring
  have hpos := integral_exp_pos (EntropyKL.integrable_exp_bounded ν hf
    (fun x => (le_abs_self _).trans (hM x)))
  have hl := (Real.log_le_iff_le_exp hpos).2 he
  have hv := EntropyKL.variational μ ν hkl f _ hf hM
  have hfi : (∫ x, f x ∂μ) = t * (μ.real A - ν.real A) := by
    simp [f, integral_const_mul, integral_sub (hgi μ) (integrable_const _), gint μ]
  rw [hfi] at hv
  dsimp [t] at hv hl
  nlinarith

theorem EntropyPinsker.proof : EntropyPinsker.Stmt := by
  intro X _ μ ν _ _
  by_cases hkl : klDiv μ ν = ∞
  · simp [hkl]
  let D := (klDiv μ ν).toReal
  let δ := Real.sqrt (D / 2)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hs : δ ^ 2 = D / 2 := Real.sq_sqrt (by positivity)
  have hv : Bg.tv μ ν ≤ ENNReal.ofReal δ := by
    apply (Bg.TotalVariationReal.proof.{_, 0} X ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩ δ hδ).1.mpr
    intro A hA
    have h := event_pinsker μ ν hkl A hA
    rw [← sq_abs] at h
    change 2 * |μ.real A - ν.real A| ^ 2 ≤ D at h
    change |μ.real A - ν.real A| ≤ δ
    nlinarith [abs_nonneg (μ.real A - ν.real A)]
  calc
    2 * Bg.tv μ ν ^ 2 ≤ 2 * (ENNReal.ofReal δ) ^ 2 := by gcongr
    _ = ENNReal.ofReal (2 * δ ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hδ]
      norm_num
    _ = klDiv μ ν := by rw [hs, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
                        exact ENNReal.ofReal_toReal hkl

end SigmaModel
