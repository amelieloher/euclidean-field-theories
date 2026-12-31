module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
public import KPZ.Proofs.SHF.KernelLimit.MomentsBound
import KPZ.Proofs.SHF.KernelLimit.Tests
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# The smoothed kernels of a limit are positive (SHF paper, Lemma 2.3(c))

Source: the proof of Lemma 2.3(c), (d), `paper-shf/sections/02-setting.tex:164-168`: "So by (b)
the kernels converge in law, jointly for finitely many arguments. The limit is finite, since it
has a finite mean, and it is positive: for `0 < λ < 1`, by (a),
`P[K^{θ_*,b}_{s,t}(x,y) < λ p_{t-s}(y-x)] ≤ liminf_{v→0} P[G^b_{s,t}(x,y) < log λ] ≤
sup_v E[|G^b_{s,t}(x,y)|]/|log λ|`, which tends to zero with `λ`."

Along a sequence `v_k → 0` with `𝒵^{(k)} → Z` in law (`FlowTendsto`), given the mean of limit
points (`LimitMean.Stmt`, through Lemma 2.3(b)):
* `tendstoInDistribution_flowKernel`: `K^b_{s,t}(x,y) → K^{Z,b}_{s,t}(x,y)` in law;
* `ae_flowKernel_toReal_pos`: almost surely `0 < K^{Z,b}_{s,t}(x,y) < ∞`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- **Convergence in law of the smoothed kernels** at one point (Lemma 2.3(b) for the test
`p_b ⊗ p_b`). -/
public theorem tendstoInDistribution_flowKernel (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (hZ : IsRandomFlow Z)
    (hconv : FlowTendsto N.P (seqFlow η v N) P Z) (q : SmoothingTriple) (x y : Plane) :
    TendstoInDistribution
      (fun k ω => (flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal) atTop
      (fun ω => (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal) N.P P := by
  have h := kernelLimit_partTests_of hM η v hv hv0 N Ω P Z hZ hconv 1
    (fun _ => smoothingTest q x y)
  have h2 := h.continuous_comp (continuous_apply (0 : Fin 1))
  simpa only [Function.comp_def, integrableTestValue_smoothingTest] using h2

/-- The heat kernel `p_{t-s}(y-x)` of a smoothing triple is positive. -/
public theorem heatKernel_smoothingTriple_pos (q : SmoothingTriple) (x y : Plane) :
    0 < heatKernel (q.1.2.2 - q.1.2.1) (y - x) :=
  Foundations.HeightHeat.kernel_pos (by linarith [q.2.2, q.2.1]) _

/-- The prelimit event `K^b < λ p` is contained in `{n + 1 ≤ |G^b|}` up to the null event
`K^b = ∞`, for `λ = e^{-(n+1)}`. -/
public theorem prelimit_subset (hv : ∀ k, 0 < v k) (k : ℕ) (q : SmoothingTriple)
    (x y : Plane) (n : ℕ) :
    (fun ω => (flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal) ⁻¹'
        Iio (Real.exp (-((n : ℝ) + 1)) * heatKernel (q.1.2.2 - q.1.2.1) (y - x)) ⊆
      {ω | ((n : ℝ) + 1) ≤ |flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω|} ∪
        {ω | ¬ flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω < ⊤} := by
  intro ω hω
  simp only [mem_preimage, mem_Iio] at hω
  by_cases htop : flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω < ⊤
  · left
    have hp := heatKernel_smoothingTriple_pos q x y
    have hκ : 0 < (flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal :=
      ENNReal.toReal_pos_iff.2 ⟨flowKernel_seqFlow_pos η v hv N k q x y ω, htop⟩
    simp only [mem_ofPred_eq]
    have hlt : flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω < -((n : ℝ) + 1) := by
      rw [flowGain, ← Real.log_exp (-((n : ℝ) + 1))]
      refine Real.log_lt_log (div_pos hκ hp) ?_
      rwa [div_lt_iff₀ hp]
    rw [abs_of_neg (by linarith)]
    linarith
  · exact Or.inr htop

/-- **The smoothed kernels of the limit are positive and finite** almost surely
(`02-setting.tex:164-168`). -/
public theorem ae_flowKernel_toReal_pos (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (hZ : IsRandomFlow Z)
    (hconv : FlowTendsto N.P (seqFlow η v N) P Z) (q : SmoothingTriple) (x y : Plane) :
    ∀ᵐ ω ∂P, 0 < (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal := by
  set p₀ := heatKernel (q.1.2.2 - q.1.2.1) (y - x)
  have hp₀ : 0 < p₀ := heatKernel_smoothingTriple_pos q x y
  obtain ⟨M, hM0, hev⟩ := eventually_measure_abs_flowGain_ge_le η v hv hv0 N q x y
  have hconvK := tendstoInDistribution_flowKernel hM hv hv0 hZ hconv q x y
  have hbound : ∀ n : ℕ, P {ω | ¬ 0 < (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal} ≤
      ENNReal.ofReal (M / ((n : ℝ) + 1)) := by
    intro n
    have hlam : 0 < Real.exp (-((n : ℝ) + 1)) * p₀ := mul_pos (Real.exp_pos _) hp₀
    have hopen := KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_liminf hconvK
      (isOpen_Iio (a := Real.exp (-((n : ℝ) + 1)) * p₀))
    refine le_trans (measure_mono fun ω hω => ?_) (hopen.trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_)))
    · simp only [mem_ofPred_eq, not_lt] at hω
      simp only [mem_preimage, mem_Iio]
      linarith
    filter_upwards [hev] with k hk
    refine (measure_mono (prelimit_subset hv k q x y n)).trans ?_
    refine (measure_union_le _ _).trans ?_
    have hnull : N.P k {ω | ¬ flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω < ⊤} =
        0 := by
      have h := ae_flowKernel_seqFlow_lt_top η v hv N k q x y
      rwa [ae_iff] at h
    rw [hnull, add_zero]
    exact hk _ (by positivity)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (M / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

end KPZ.SHF
