module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

/-! Closedness of an L² covariance bound under joint approximation (L6623). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.MassPlaneSlab

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private noncomputable def oneLp (μ : Measure Ω) [IsProbabilityMeasure μ] : Lp ℝ 2 μ :=
  (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp _

private noncomputable def covLp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Lp ℝ 2 μ) : ℝ :=
  ⟪f, g⟫_ℝ - ⟪f, oneLp μ⟫_ℝ * ⟪g, oneLp μ⟫_ℝ

omit [IsProbabilityMeasure μ] in
private theorem inner_toLp {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    ⟪hF.toLp F, hG.toLp G⟫_ℝ = ∫ x, F x * G x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private theorem covariance_toLp {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covLp μ (hF.toLp F) (hG.toLp G) = covariance F G μ := by
  rw [covariance_eq_sub hF hG]
  unfold covLp oneLp
  rw [inner_toLp hF hG, inner_toLp hF (memLp_const 1), inner_toLp hG (memLp_const 1)]
  simp

private theorem variance_toLp {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    covLp μ (hF.toLp F) (hF.toLp F) = variance F μ :=
  (covariance_toLp hF hF).trans (covariance_self hF.aemeasurable)

private theorem continuous_covLp {X : Type*} [TopologicalSpace X] {f g : X → Lp ℝ 2 μ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => covLp μ (f x) (g x) :=
  (hf.inner hg).sub ((hf.inner continuous_const).mul (hg.inner continuous_const))

omit [IsProbabilityMeasure μ] in
private theorem edist_toLp_eq {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    edist (hF.toLp F) (hG.toLp G) = eLpNorm (F - G) 2 μ := by
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae (hF.coeFn_toLp.sub hG.coeFn_toLp)

/-- A fixed covariance inequality for arbitrarily close L² approximants holds
for the limiting pair. -/
theorem covariance_bound_of_approximation (c : ℝ) {F G : Ω → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ P Q : Ω → ℝ,
      MemLp P 2 μ ∧ MemLp Q 2 μ ∧
      eLpNorm (P - F) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm (Q - G) 2 μ < ENNReal.ofReal ε ∧
      |covariance P Q μ| ≤ c * Real.sqrt (variance P μ * variance Q μ)) :
    |covariance F G μ| ≤ c * Real.sqrt (variance F μ * variance G μ) := by
  let S : Set (Lp ℝ 2 μ × Lp ℝ 2 μ) :=
    {z | |covLp μ z.1 z.2| ≤ c * Real.sqrt (covLp μ z.1 z.1 * covLp μ z.2 z.2)}
  have hc : IsClosed S := isClosed_le
    (continuous_covLp continuous_fst continuous_snd).abs
    (continuous_const.mul ((continuous_covLp continuous_fst continuous_fst).mul
      (continuous_covLp continuous_snd continuous_snd)).sqrt)
  have hm : (hF.toLp F, hG.toLp G) ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨P, Q, hP, hQ, hp, hq, hcov⟩ := h ε hε
    refine ⟨(hP.toLp P, hQ.toLp Q), ?_, ?_⟩
    · simpa only [S, Set.mem_ofPred_eq, variance_toLp, covariance_toLp] using hcov
    · apply edist_lt_ofReal.mp
      rw [edist_comm, Prod.edist_eq]
      change max (edist (hP.toLp P) (hF.toLp F))
        (edist (hQ.toLp Q) (hG.toLp G)) < _
      rw [edist_toLp_eq, edist_toLp_eq, max_lt_iff]
      exact ⟨hp, hq⟩
  have hmem := hc.closure_subset hm
  simpa only [S, Set.mem_ofPred_eq, variance_toLp, covariance_toLp] using hmem

end SigmaModel.MassPlaneSlab
