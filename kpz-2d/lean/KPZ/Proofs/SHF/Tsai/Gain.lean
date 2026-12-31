module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Proofs.SHF.Tsai.Law
public import KPZ.Statements.SHF.Tsai
import KPZ.Proofs.SHF.KernelLimit.Moments
import KPZ.Proofs.SHF.LimitProps.Mean
import KPZ.Proofs.SHF.LimitPoints.Exists
import KPZ.Proofs.SHF.Scaling

/-!
# Gains of flows with equal laws, and uniform limits in the strength

* `identDistrib_flowGain` — a random flow with the finite-dimensional laws of a reference limit
  point `Z` has gains with the laws of the gains of `Z`: the reference kernels converge in law to
  both flows (`flowTendsto_of_sameFddLaw`), so the gains of the kernels converge in law to the
  gains of both (Lemma 2.3, `tendstoInDistribution_flowGain`), and limits in law are unique.
* `identDistrib_flowGain_dilate` — the same for the dilation `dilate R Z` and a flow `Z'` with its
  laws, at the gains `G^{b}_{0,T}(0,0)` (Lemma 2.2, `scaling_partKernel`).
* `exists_subseq_flowTendsto_ref` — with `TsaiFacts θ_*`, along every sequence `v_k → 0` some
  subsequence of the reference kernels converges in law to a given reference limit point.
* `uniform_of_subseq` — a quantity of the equation at strength `v` that converges to `L` along a
  subsequence of every sequence `v_k → 0` (and every sequence of noises) tends to `L` as `v → 0`,
  uniformly in the realisation of the noise.
* `gammaZero_thetaStar_mul` — `γ₀ e^{-c_ρ} = γ_*` for a reference limit point.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.SHF.TsaiProof

open LimitPointsProof

section Gain

variable {η : Mollifier} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]

/-- **Equal laws give equal laws of the gains.** If `W` is a random flow with the
finite-dimensional laws of a reference limit point `Z`, the gains of `W` and `Z` at every point
have the same law. -/
public theorem identDistrib_flowGain {Z : Flow Ω₁} {W : Flow Ω₂} (hZ : IsRefLimitPoint η P₁ Z)
    (hW : IsRandomFlow W)
    (hWm : ∀ (n : ℕ) (j : Fin n → FlowTest),
      AEMeasurable (fun ω (i : Fin n) => flowPairings W (j i) ω) P₂)
    (hs : SameFddLaw P₁ (flowPairings Z) P₂ (flowPairings W)) (q : SmoothingTriple)
    (x y : Plane) :
    IdentDistrib (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y) (flowGain W q.1.1 q.1.2.1 q.1.2.2 x y)
      P₁ P₂ := by
  obtain ⟨hr, v, hv, hv0, N, hconv⟩ := hZ
  have h1 := tendstoInDistribution_flowGain limitMean hv hv0 hr hconv q x y
  have h2 := tendstoInDistribution_flowGain limitMean hv hv0 hW
    (flowTendsto_of_sameFddLaw hconv hs hWm) q x y
  exact ⟨h1.aemeasurable_limit, h2.aemeasurable_limit, tendstoInDistribution_unique _ h1 h2⟩

/-- The gain of `dilate R Y` at `(b, 0, T)` is the gain of `Y` at `(b/R², 0, T/R²)`
(Lemma 2.2). -/
theorem flowGain_dilate {Ω : Type} [MeasurableSpace Ω] (Y : Flow Ω) {R : ℝ} (hR : 0 < R)
    {b : ℝ} (hb : 0 < b) (T : ℝ) :
    flowGain (dilate R Y) b 0 T 0 0 = flowGain Y (b / R ^ 2) 0 (T / R ^ 2) 0 0 := by
  funext ω
  have h := (scaling_partKernel Ω Y R (b / R ^ 2) 0 (T / R ^ 2) 0 0 ω hR
    (div_pos hb (by positivity))).2
  rw [show R ^ 2 * (b / R ^ 2) = b by field_simp, show R ^ 2 * (T / R ^ 2) = T by field_simp,
    mul_zero, smul_zero] at h
  exact h.symm

/-- **Equal laws give equal laws of the gains, for dilations.** If `Z'` is a random flow with
the finite-dimensional laws of `dilate R Z`, `Z` a reference limit point, then for `0 < b` and
`2b < T` the gains `G^b_{0,T}(0,0)` of the two flows have the same law. -/
public theorem identDistrib_flowGain_dilate {Z : Flow Ω₁} (hZ : IsRefLimitPoint η P₁ Z) {R : ℝ}
    (hR : 0 < R) {Z' : Flow Ω₂} (hZ' : IsRandomFlow Z')
    (hZ'm : ∀ (n : ℕ) (j : Fin n → FlowTest),
      AEMeasurable (fun ω (i : Fin n) => flowPairings Z' (j i) ω) P₂)
    (hs : SameFddLaw P₁ (flowPairings (dilate R Z)) P₂ (flowPairings Z')) {b T : ℝ}
    (hb : 0 < b) (hT : 2 * b < T) :
    IdentDistrib (flowGain (dilate R Z) b 0 T 0 0) (flowGain Z' b 0 T 0 0) P₁ P₂ := by
  have hR' : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
  have hs' : SameFddLaw P₁ (flowPairings Z) P₂ (flowPairings (dilate R⁻¹ Z')) := by
    have h := sameFddLaw_dilate hs
      (aemeasurable_dilate (aemeasurable_of_isRefLimitPoint hZ) hR.ne') hZ'm hR'
    rwa [dilate_dilate, inv_mul_cancel₀ hR.ne', dilate_one] at h
  have hZ'W : Z' = dilate R (dilate R⁻¹ Z') := by
    rw [dilate_dilate, mul_inv_cancel₀ hR.ne', dilate_one]
  have hq : 0 + 2 * (b / R ^ 2) < T / R ^ 2 := by
    rw [zero_add, show 2 * (b / R ^ 2) = 2 * b / R ^ 2 by ring]
    exact div_lt_div_of_pos_right hT (by positivity)
  let q : SmoothingTriple := ⟨(b / R ^ 2, 0, T / R ^ 2), div_pos hb (by positivity), hq⟩
  rw [hZ'W, flowGain_dilate _ hR hb, flowGain_dilate _ hR hb]
  exact identDistrib_flowGain hZ (isRandomFlow_dilate hZ' hR') (aemeasurable_dilate hZ'm hR')
    hs' q 0 0

end Gain

/-- θ-limit points are random flows. -/
public theorem isRandomFlow_of_isLimitPoint {η : Mollifier} {θ : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}
    (hZ : IsLimitPoint η θ P Z) : IsRandomFlow Z := by
  obtain ⟨Z₀, hZ₀, rfl⟩ := hZ
  exact isRandomFlow_dilate hZ₀.1 (Real.exp_pos _).ne'

/-- **With `TsaiFacts θ_*` every sequence of reference kernels has a subsequence converging to a
given reference limit point.** -/
public theorem exists_subseq_flowTendsto_ref {η : Mollifier} (hT : TsaiFacts (thetaStar η))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z₀ : Flow Ω₀}
    (hZ₀ : IsRefLimitPoint η P₀ Z₀) {v : ℕ → ℝ} (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      FlowTendsto (fun k => N.P (φ k))
        (fun k => kernelFlow η (refCutoff (v (φ k))) (v (φ k)) (N.ξ (φ k))) P₀ Z₀ := by
  obtain ⟨φ, hφ, Ω, _, P, _, Z, hZ, hconv⟩ := refLimitExists η v hv hv0 N
  have hZr : IsRefLimitPoint η P Z :=
    ⟨hZ, fun k => v (φ k), fun k => hv _, hv0.comp hφ.tendsto_atTop, subNoise N φ, hconv⟩
  have hs := hT η η Ω Ω₀ P P₀ Z Z₀ (isLimitPoint_thetaStar hZr) (isLimitPoint_thetaStar hZ₀)
  exact ⟨φ, hφ, flowTendsto_of_sameFddLaw hconv hs (aemeasurable_of_isRefLimitPoint hZ₀)⟩

/-- **From subsequences to the uniform limit `v → 0`.** If, along every sequence of strengths
`v_k → 0` and every sequence of noises, some subsequence of `F(v_k)` tends to `L`, then `F(v)`
tends to `L` as `v → 0`, uniformly in the realisation of the noise. -/
public theorem uniform_of_subseq
    (F : ℝ → (Ω : Type) → [MeasurableSpace Ω] → Measure Ω → (NoiseSpace ⊤ → Ω → ℝ) → ℝ)
    (L : ℝ)
    (h : ∀ v : ℕ → ℝ, (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) → ∀ N : NoiseSequence,
      ∃ φ : ℕ → ℕ, Tendsto (fun k => F (v (φ k)) (N.Ω (φ k)) (N.P (φ k)) (N.ξ (φ k))) atTop
        (𝓝 L))
    (e : ℝ) (he : 0 < e) : ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v < v₀ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P → |F v Ω P ξ - L| < e := by
  by_contra hcon
  push Not at hcon
  choose v hv hvlt Ω mΩ P hP ξ hξ hbad using
    fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  let N : NoiseSequence := ⟨Ω, mΩ, P, hP, ξ, hξ⟩
  have hv0 : Tendsto v atTop (𝓝 0) := squeeze_zero (fun k => (hv k).le) (fun k => (hvlt k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ⟩ := h v hv hv0 N
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hφ e he
  have h1 := hk k le_rfl
  have h2 := hbad (φ k)
  rw [Real.dist_eq] at h1
  exact absurd h1 (not_lt.2 h2)

/-- `γ₀ e^{-c_ρ} = γ_*` for a reference limit point: `R_*(θ_*) = 1` and `θ_* = -c_ρ`. -/
public theorem gammaZero_thetaStar_mul (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Flow Ω) :
    gammaZero η (thetaStar η) P Z * Real.exp (-tuningConst η) = flowFreeEnergy P Z 1 := by
  rw [gammaZero, unitLength_thetaStar, one_pow, thetaStar, neg_neg, mul_right_comm,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Convergence in `L¹` gives convergence of the means.** -/
public theorem tendsto_integral_of_eLpNorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → Ω → ℝ} {c : ℝ}
    (h : Tendsto (fun T => eLpNorm (fun ω => f T ω - c) (ENNReal.ofReal 1) P) atTop (𝓝 0)) :
    Tendsto (fun T => ∫ ω, f T ω ∂P) atTop (𝓝 c) := by
  rw [ENNReal.ofReal_one] at h
  have hfin : ∀ᶠ T in atTop, eLpNorm (fun ω => f T ω - c) 1 P < ⊤ :=
    h.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hint : ∀ᶠ T in atTop, Integrable (f T) P := by
    filter_upwards [hfin] with T hT
    have h1 : Integrable (fun ω => f T ω - c) P := memLp_one_iff_integrable.1 hT
    exact (h1.add (integrable_const c)).congr (ae_of_all _ fun ω => sub_add_cancel (f T ω) c)
  have h2 := tendsto_integral_of_L1' (fun _ : Ω => c) hint h
  simpa using h2

end KPZ.SHF.TsaiProof
