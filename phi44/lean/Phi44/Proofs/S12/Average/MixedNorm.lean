module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith

/-!
# Entrywise (L^2) norms and one-link contraction

The conditional Cauchy–Schwarz estimate and summation over the output
columns in Step 5, paper lines 4263–4267.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem lp_two {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [ENorm E]
    {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  norm_num [ENNReal.rpow_two]

private theorem integral_norm_mul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} {a : Ω → ℂ} (hf : MemLp f 2 μ) (ha : MemLp a 2 μ) :
    ‖∫ x, (f x : ℂ) * a x ∂μ‖ₑ ≤ eLpNorm f 2 μ * eLpNorm a 2 μ := by
  have hc : MemLp (fun x => (f x : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' hf
  have hi : Integrable (fun x => (f x : ℂ) * a x) μ := hc.integrable_mul ha
  have hnorm : ‖∫ x, (f x : ℂ) * a x ∂μ‖ₑ ≤ ∫⁻ x, ‖(f x : ℂ) * a x‖ₑ ∂μ := by
    simp_rw [← ofReal_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
  have he (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
    hf.aemeasurable.enorm ha.aemeasurable.enorm
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hh
  refine hnorm.trans ?_
  simpa only [enorm_mul, he,
    lp_two hf.aestronglyMeasurable, lp_two ha.aestronglyMeasurable] using hh

/-- At each conditioning field, each output entry is bounded by the
weighted sum of the posterior norms of the input entries. -/
public theorem one_link_entry_le {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (J : Ω → U → ℝ) (a : Ω → U → ℂ) (K : U → ℝ≥0∞)
    (hJ : ∀ u, MemLp (fun φ => J φ u) 2 μ)
    (ha : ∀ u, MemLp (fun φ => a φ u) 2 μ)
    (hK : ∀ u, eLpNorm (fun φ => J φ u) 2 μ ≤ K u) :
    ‖∫ φ, ∑ u, (J φ u : ℂ) * a φ u ∂μ‖ₑ ≤ ∑ u, K u * eLpNorm (fun φ => a φ u) 2 μ := by
  have hI (u : U) : Integrable (fun φ => (J φ u : ℂ) * a φ u) μ :=
    (Complex.ofRealCLM.comp_memLp' (hJ u)).integrable_mul (ha u)
  rw [integral_finsetSum _ (fun u _ => hI u)]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  exact (integral_norm_mul_le μ (hJ u) (ha u)).trans (mul_le_mul' (hK u) le_rfl)

private theorem sqrt_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

/-- Integrating the conditional second moments gives the (L^2) entry
bound of (4192) whenever the input law is the average posterior. -/
public theorem one_link_marginal_le {Ω Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype U] (ν : Measure Y) (P : Y → Measure Ω) (hP : Measurable P)
    (a : Ω → U → ℂ) (ha : ∀ u, Measurable (fun φ => a φ u))
    (c : Y → ℂ) (hc : AEStronglyMeasurable c ν) (K : U → ℝ≥0∞)
    (h : ∀ᵐ y ∂ν, ‖c y‖ₑ ≤ ∑ u, K u * eLpNorm (fun φ => a φ u) 2 (P y)) :
    eLpNorm c 2 ν ≤ ∑ u, K u * eLpNorm (fun φ => a φ u) 2 (ν.bind P) := by
  let R (u : U) (y : Y) := (∫⁻ φ, ‖a φ u‖ₑ ^ (2 : ℕ) ∂P y) ^ (1 / 2 : ℝ)
  have hψ (u : U) : Measurable (fun φ => ‖a φ u‖ₑ ^ (2 : ℕ)) :=
    (ha u).enorm.pow_const _
  have hR (u : U) : Measurable (R u) :=
    ((Measure.measurable_lintegral (hψ u)).comp hP).pow_const _
  have hKR (u : U) : AEStronglyMeasurable (fun y => K u * R u y) ν :=
    (measurable_const.mul (hR u)).aestronglyMeasurable
  have he (u : U) :
      eLpNorm (fun y => K u * R u y) 2 ν = K u * eLpNorm (fun φ => a φ u) 2 (ν.bind P) := by
    rw [lp_two (hKR u), lp_two (ha u).aestronglyMeasurable]
    change (∫⁻ y, (K u * R u y) ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) = _
    simp_rw [mul_pow, R, sqrt_sq]
    have hI : Measurable (fun y => ∫⁻ φ, ‖a φ u‖ₑ ^ (2 : ℕ) ∂P y) :=
      (Measure.measurable_lintegral (hψ u)).comp hP
    rw [lintegral_const_mul'' _ hI.aemeasurable,
      ← Measure.lintegral_bind hP.aemeasurable (hψ u).aemeasurable,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  have h₁ : eLpNorm c 2 ν ≤ eLpNorm (∑ u, fun y => K u * R u y) 2 ν := by
    apply eLpNorm_mono_enorm_ae hc
    filter_upwards [h] with y hy
    change ‖c y‖ₑ ≤ (∑ u, fun y => K u * R u y) y
    rw [Finset.sum_apply]
    simpa only [R, lp_two ((ha _).aestronglyMeasurable)] using hy
  exact h₁.trans ((eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq (Finset.sum_congr rfl fun u _ => he u))

/-- The column summation in (4193) is valid for each row individually. -/
public theorem sum_link_columns {U V : Type*} [Fintype U] [Fintype V]
    (K : U → V → ℝ≥0∞) (a : U → ℝ≥0∞) (c : V → ℝ≥0∞) (q : ℝ≥0∞)
    (h : ∀ v, c v ≤ ∑ u, K u v * a u) (hq : ∀ u, ∑ v, K u v ≤ q) :
    ∑ v, c v ≤ q * ∑ u, a u := by
  calc
    _ ≤ ∑ v, ∑ u, K u v * a u := Finset.sum_le_sum fun v _ => h v
    _ = ∑ u, (∑ v, K u v) * a u := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => mul_le_mul' (hq u) le_rfl

end Phi44.Proofs.Average
