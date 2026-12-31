module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import Phi44.Proofs.S9.Flow.WeightedField
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith

/-!
# Tightness from weighted coordinate moments

Markov's inequality and a summable envelope give compact boxes
carrying arbitrarily large common mass, for the weak limits at
paper lines 2934 and 2940.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- A common summable coordinate envelope gives tightness when the
first-moment bounds divided by that envelope are also summable. -/
public theorem criticalFlow_weightedTight {ι η : Type*} [Countable ι]
    [MeasurableSpace ((lp (fun _ : ι => ℝ) 1))] [BorelSpace ((lp (fun _ : ι => ℝ) 1))]
    (μ : η → ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1))) {A B : ι → ℝ}
    (hB : Summable B) (hB0 : ∀ i, 0 < B i) (hAB : Summable (fun i => A i / B i))
    (hA : ∀ i, 0 ≤ A i)
    (hi : ∀ n i, Integrable (fun x : (lp (fun _ : ι => ℝ) 1) => |x i|) (μ n))
    (hAμ : ∀ n i, (∫ x : (lp (fun _ : ι => ℝ) 1), |x i| ∂(μ n : Measure ((lp (fun _ : ι => ℝ) 1)))) ≤ A i) :
    IsTightMeasureSet (range fun n => (μ n : Measure ((lp (fun _ : ι => ℝ) 1)))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let T := ∑' i, A i / B i
  have hT : 0 ≤ T := tsum_nonneg fun i => div_nonneg (hA i) (hB0 i).le
  let e := min 1 ε
  have he : 0 < e := lt_min (by norm_num) hε
  have he' : e ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top)
  let r := (T + 1) / e.toReal
  have hr : 0 < r := div_pos (by linarith only [hT]) (ENNReal.toReal_pos he.ne' he')
  let K := {x : (lp (fun _ : ι => ℝ) 1) | ∀ i, |x i| ≤ r * B i}
  refine ⟨K, criticalFlow_isCompact_summableBox (hB.mul_left r), ?_⟩
  rintro _ ⟨n, rfl⟩
  let S (i : ι) := {x : (lp (fun _ : ι => ℝ) 1) | r * B i < |x i|}
  have hK : Kᶜ = ⋃ i, S i := by
    ext x
    simp only [K, S, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, mem_iUnion]
  have hS (i : ι) : (μ n : Measure ((lp (fun _ : ι => ℝ) 1))) (S i) ≤ ENNReal.ofReal (A i / (r * B i)) := by
    have hpos : 0 < r * B i := mul_pos hr (hB0 i)
    have hh := ((hi n i).div_const (r * B i)).measure_le_integral
      (ae_of_all _ fun x => div_nonneg (abs_nonneg (x i)) hpos.le)
      (s := S i) (fun x hx => (le_div_iff₀ hpos).2 (by simpa only [one_mul] using hx.le))
    rw [integral_div] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hAμ n i) hpos.le))
  have hh : Summable (fun i => A i / (r * B i)) := by
    simpa only [div_mul_eq_div_div, mul_comm r] using hAB.div_const r
  calc
    _ ≤ ∑' i, (μ n : Measure ((lp (fun _ : ι => ℝ) 1))) (S i) := by
      rw [hK]
      exact measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (A i / (r * B i)) := ENNReal.tsum_le_tsum hS
    _ = ENNReal.ofReal (T / r) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => div_nonneg (hA i) (mul_pos hr (hB0 i)).le) hh]
      simp only [T, div_mul_eq_div_div, mul_comm r, tsum_div_const]
    _ ≤ e := by
      rw [← ENNReal.ofReal_toReal he']
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hr]
      have hR : e.toReal * r = T + 1 := by
        rw [mul_comm, show r = _ from rfl, div_mul_cancel₀ _ (ENNReal.toReal_pos he.ne' he').ne']
      rw [hR]
      linarith
    _ ≤ ε := min_le_right _ _

end Phi44.Proofs
