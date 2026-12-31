module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Covariance: `L²` limits
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory Filter
open scoped Topology ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem exists_L2_limit {X : ℕ → Ω → ℝ} (hmem : ∀ n, MemLp (X n) 2 P)
    (hc : ∀ ε > 0, ∃ N : ℕ, ∀ n n' : ℕ, N ≤ n → n ≤ n' →
      (eLpNorm (fun ω => X n ω - X n' ω) 2 P).toReal < ε) :
    ∃ L : Ω → ℝ, Measurable L ∧ MemLp L 2 P ∧
      Tendsto (fun n => eLpNorm (fun ω => X n ω - L ω) 2 P) atTop (𝓝 0) := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  set x : ℕ → Lp ℝ 2 P := fun n => (hmem n).toLp (X n) with hx
  have hdist : ∀ n n' : ℕ, dist (x n) (x n') = (eLpNorm (fun ω => X n ω - X n' ω) 2 P).toReal := by
    intro n n'
    rw [Lp.dist_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hmem n).coeFn_toLp, (hmem n').coeFn_toLp] with ω h2 h3
    simp only [Pi.sub_apply, hx]
    rw [h2, h3]
  have hcs : CauchySeq x := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, hdist]
    exact hN N n le_rfl hn
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨fun ω => (l : Ω → ℝ) ω, (Lp.stronglyMeasurable l).measurable, Lp.memLp l, ?_⟩
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' x l).1 hl
  refine h1.congr fun n => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hmem n).coeFn_toLp] with ω h2
  simp only [Pi.sub_apply, hx]
  rw [h2]

end YMFlow.M1.Covariance
