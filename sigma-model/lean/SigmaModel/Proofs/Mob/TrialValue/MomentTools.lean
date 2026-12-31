module

public import SigmaModel.Proofs.Mob.TrialValue.Geometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Coordinate and Lp calculus for the trial estimates at L5521–L5531. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTrialValueTools

theorem norm_firstCoord_le {n : ℕ} (v : Amb n) : |firstCoord v| ≤ ‖v‖ := by
  unfold firstCoord
  split_ifs with hn
  · exact PiLp.norm_apply_le v ⟨0, hn⟩
  · simp

theorem firstCoord_sum {n : ℕ} {I : Type*} [Fintype I] (v : I → Amb n) :
    firstCoord (∑ i, v i) = ∑ i, firstCoord (v i) := by
  by_cases hn : 0 < n
  · simp [firstCoord, hn, WithLp.ofLp_sum]
  · simp [firstCoord, hn]

theorem firstCoord_smul {n : ℕ} (a : ℝ) (v : Amb n) :
    firstCoord (a • v) = a * firstCoord v := by
  by_cases hn : 0 < n <;> simp [firstCoord, hn, PiLp.smul_apply]

theorem continuous_firstCoord {n : ℕ} : Continuous (firstCoord : Amb n → ℝ) := by
  unfold firstCoord
  split_ifs with hn
  · exact (EuclideanSpace.proj ⟨0, hn⟩ : Amb n →L[ℝ] ℝ).continuous
  · exact continuous_const

/-- A finite sum with real bounds in Lp, using Minkowski. -/
theorem sum_Lp_bound {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : I → Ω → E) (C : I → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hf : ∀ i, eLpNorm (f i) p μ ≤ ENNReal.ofReal (C i)) :
    eLpNorm (fun q => ∑ i, f i q) p μ ≤ ENNReal.ofReal (∑ i, C i) := by
  rw [show (fun q => ∑ i, f i q) = ∑ i, f i by funext q; simp]
  exact (eLpNorm_sum_le hp).trans (by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hC i)]
    exact Finset.sum_le_sum fun i _ => hf i)

theorem constant_Lp_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0)
    (f : Ω → E) (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ q, ‖f q‖ ≤ C) : eLpNorm f p μ ≤ ENNReal.ofReal C := by
  refine (eLpNorm_mono_real hf h).trans_eq ?_
  rw [eLpNorm_const C hp (IsProbabilityMeasure.ne_zero _), ← ofReal_norm,
    Real.norm_eq_abs, abs_of_nonneg hC, measure_univ, ENNReal.one_rpow, mul_one]

/-- Multiplication by a complex coefficient scales a moment by its modulus. -/
theorem complex_mul_Lp_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) (f : Ω → ℂ) (c : ℂ) {C A : ℝ} (hC : 0 ≤ C)
    (hc : ‖c‖ ≤ C) (hf : eLpNorm f p μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun q => c * f q) p μ ≤ ENNReal.ofReal (C * A) := by
  change eLpNorm (c • f) _ _ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, ENNReal.ofReal_mul hC]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hf

/-- Averaging a family of vector errors preserves a uniform L^p estimate. -/
theorem average_Lp_bound {R d s : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : Site R R) (hd : 0 < d) (f : Site R R → Ω → E)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ a', eLpNorm (f a') p μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun q => mobAverage a s d (fun a' => f a' q)) p μ ≤ ENNReal.ofReal C := by
  have h := sum_Lp_bound μ hp (fun x : MobOffset d => f (corner a s x)) (fun _ => C)
    (fun _ => hC) (fun x => hf (corner a s x))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : (fun q => mobAverage a s d (fun a' => f a' q)) =
      ((d : ℝ)^2)⁻¹ • (fun q => ∑ x : MobOffset d, f (corner a s x) q) := by
    simp [mobAverage, corner, Pi.smul_def]
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp [Fintype.card_prod]
  field_simp

end SigmaModel.MobTrialValueTools
