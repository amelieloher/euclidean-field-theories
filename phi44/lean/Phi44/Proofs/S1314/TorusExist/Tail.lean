module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Gaussian fourth-moment tails and a geometric Borel–Cantelli lemma (background for `torusLangevinExists`)
-/

@[expose] public section

namespace Phi44.Proofs.TorusExist

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- The fourth-moment Markov bound for a centred Gaussian: `N(0,v){|y| > a} ≤ c v² / a⁴` with an absolute constant `c`. -/
theorem gaussian_tail : ∃ c : ℝ, 0 ≤ c ∧ ∀ (v : ℝ≥0) (a : ℝ), 0 < a →
    gaussianReal 0 v {y | a < |y|} ≤ ENNReal.ofReal (c * (v : ℝ) ^ 2 / a ^ 4) := by
  have hint : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [id]
    rw [Real.norm_eq_abs]
    exact Even.pow_abs ⟨2, rfl⟩ z
  refine ⟨∫ z, z ^ 4 ∂gaussianReal 0 1, integral_nonneg fun z => by positivity, fun v a ha => ?_⟩
  set N1 := gaussianReal 0 1 with hN1
  set c := ∫ z, z ^ 4 ∂N1 with hc
  have hmap : N1.map (fun z => Real.sqrt v * z) = gaussianReal 0 v := by
    rw [hN1, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt]
  have hS : MeasurableSet {y : ℝ | a < |y|} := measurableSet_lt measurable_const (by fun_prop)
  rw [← hmap, Measure.map_apply (by fun_prop) hS]
  have hf : Integrable (fun z : ℝ => (Real.sqrt v * z) ^ 4) N1 := by
    have := hint.const_mul (Real.sqrt v ^ 4)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [mul_pow]
  have hint_eq : ∫ z, (Real.sqrt v * z) ^ 4 ∂N1 = (v : ℝ) ^ 2 * c := by
    simp only [mul_pow]
    rw [integral_const_mul]
    congr 1
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt v.coe_nonneg]
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := N1) (f := fun z => (Real.sqrt v * z) ^ 4)
    (Eventually.of_forall fun z => by positivity) hf (a ^ 4)
  rw [hint_eq] at hmark
  have hsub : (fun z => Real.sqrt v * z) ⁻¹' {y : ℝ | a < |y|} ⊆ {z | a ^ 4 ≤ (Real.sqrt v * z) ^ 4} := by
    intro z hz
    change a < |Real.sqrt v * z| at hz
    change a ^ 4 ≤ (Real.sqrt v * z) ^ 4
    have h1 : a ^ 4 ≤ |Real.sqrt v * z| ^ 4 := pow_le_pow_left₀ ha.le hz.le 4
    rwa [Even.pow_abs ⟨2, rfl⟩] at h1
  calc N1 ((fun z => Real.sqrt v * z) ⁻¹' {y : ℝ | a < |y|}) ≤ N1 {z | a ^ 4 ≤ (Real.sqrt v * z) ^ 4} :=
        measure_mono hsub
    _ = ENNReal.ofReal (N1.real {z | a ^ 4 ≤ (Real.sqrt v * z) ^ 4}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (c * (v : ℝ) ^ 2 / a ^ 4) := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ (by positivity)]
        linarith

/-- The tail bound for a random variable with Gaussian law. -/
theorem tail_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0} (c : ℝ)
    (hc : ∀ (v : ℝ≥0) (a : ℝ), 0 < a → gaussianReal 0 v {y | a < |y|} ≤ ENNReal.ofReal (c * (v : ℝ) ^ 2 / a ^ 4))
    (hY : HasLaw Y (gaussianReal 0 v) P) {a : ℝ} (ha : 0 < a) :
    P {ω | a < |Y ω|} ≤ ENNReal.ofReal (c * (v : ℝ) ^ 2 / a ^ 4) := by
  have hS : MeasurableSet {y : ℝ | a < |y|} := measurableSet_lt measurable_const (by fun_prop)
  have : P {ω | a < |Y ω|} = gaussianReal 0 v {y | a < |y|} := by
    rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable hS]; rfl
  rw [this]; exact hc v a ha

/-- A geometric Borel–Cantelli lemma. -/
theorem ae_eventually_notMem_of_geometric {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Set Ω)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r < 1) (h : ∀ n, P (E n) ≤ ENNReal.ofReal (C * r ^ n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  refine ae_eventually_notMem ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
  · exact ENNReal.ofReal_ne_top
  · exact (summable_geometric_of_lt_one hr0 hr).mul_left C

end Phi44.Proofs.TorusExist
