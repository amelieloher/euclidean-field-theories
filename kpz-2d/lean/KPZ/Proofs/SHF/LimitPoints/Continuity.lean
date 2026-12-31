module

public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.Modulus
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Continuity in probability of the limit points in the times

The time modulus of the mollified flows (`KPZ.SHF.timeModulus`, uniform in `v ≤ 1`) passes to
every reference limit point: the pair `(𝒵^k_{s,t}(f), 𝒵^k_{s',t'}(f))` converges in law, and
`min(1, |x - y|)` is bounded and continuous, so `E min(1, |Z_{s,t}(f) - Z_{s',t'}(f)|) ≤ ε` for
`(s', t')` near `(s, t)` (`limit_modulus`). Markov's inequality gives the continuity in
probability (`limitContinuity_of`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported BoundedContinuousFunction

namespace KPZ.SHF.LimitPointsProof

/-- The truncated distance `min(1, |x₀ - x₁|)` of two coordinates, bounded and continuous. -/
@[expose] public noncomputable def truncDist : (Fin 2 → ℝ) →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.toNNReal (min 1 |x 0 - x 1|), continuous_real_toNNReal.comp
      (continuous_const.min ((continuous_apply 0).sub (continuous_apply 1)).abs)⟩ 1 (by
      intro x y
      simp only [ContinuousMap.coe_mk]
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (le_min zero_le_one (abs_nonneg _)),
        Real.coe_toNNReal _ (le_min zero_le_one (abs_nonneg _))]
      have h1 := min_le_left 1 |x 0 - x 1|
      have h2 := min_le_left 1 |y 0 - y 1|
      have h3 := le_min zero_le_one (abs_nonneg (x 0 - x 1))
      have h4 := le_min zero_le_one (abs_nonneg (y 0 - y 1))
      rw [abs_sub_le_iff]
      constructor <;> linarith)

public theorem truncDist_apply (x : Fin 2 → ℝ) :
    (truncDist x : ℝ≥0∞) = ENNReal.ofReal (min 1 |x 0 - x 1|) := rfl

/-- **The modulus of a limit point.** -/
public theorem limit_modulus {η : Mollifier} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Flow Ω} (hZ : IsRefLimitPoint η P Z)
    (f : C_c(Plane × Plane, ℝ)) {s t : ℝ} (hst : s < t) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s' t' : ℝ, |s' - s| < δ → |t' - t| < δ →
      AEMeasurable (fun ω => ENNReal.ofReal (min 1 |pairing Z s t f ω - pairing Z s' t' f ω|))
        P ∧
      ∫⁻ ω, ENNReal.ofReal (min 1 |pairing Z s t f ω - pairing Z s' t' f ω|) ∂P ≤
        ENNReal.ofReal e := by
  obtain ⟨-, v, hv, hv0, N, hconv⟩ := hZ
  obtain ⟨δ, hδ, hmod⟩ := timeModulus η f s t hst e he
  refine ⟨min δ ((t - s) / 2), by positivity, fun s' t' hs ht => ?_⟩
  have hs1 := hs.trans_le (min_le_left _ _)
  have ht1 := ht.trans_le (min_le_left _ _)
  have hs2 := abs_lt.1 (hs.trans_le (min_le_right _ _))
  have ht2 := abs_lt.1 (ht.trans_le (min_le_right _ _))
  have hst' : s' < t' := by linarith
  let j : Fin 2 → FlowTest := ![⟨(s, t, f), hst⟩, ⟨(s', t', f), hst'⟩]
  have hc := hconv 2 j
  have hG : Measurable fun x : Fin 2 → ℝ => (truncDist x : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp truncDist.continuous).measurable
  have hT := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hc.tendsto truncDist
  simp only [ProbabilityMeasure.coe_mk] at hT
  rw [lintegral_map' hG.aemeasurable hc.aemeasurable_limit] at hT
  have hT' := hT.congr fun k => lintegral_map' hG.aemeasurable (hc.forall_aemeasurable k)
  simp only [truncDist_apply, j, flowPairings] at hT'
  refine ⟨?_, le_of_tendsto hT' ?_⟩
  · have hm := hG.comp_aemeasurable hc.aemeasurable_limit
    simp only [Function.comp_def, truncDist_apply, j, flowPairings] at hm
    exact hm
  · filter_upwards [hv0.eventually (Iic_mem_nhds one_pos)] with k hk
    exact hmod (v k) (hv k) hk (N.Ω k) (N.P k) (N.ξ k) (N.white k) s' t' hs1 ht1

/-- **Continuity in probability in the times of a reference limit point.** -/
public theorem limitContinuity_of {η : Mollifier} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} (hZ : IsRefLimitPoint η P Z)
    {s t : ℝ} (hst : s < t) (f : C_c(Plane × Plane, ℝ)) :
    TendstoInMeasure P (fun (st : ℝ × ℝ) ω => pairing Z st.1 st.2 f ω) (𝓝 (s, t))
      (pairing Z s t f) := by
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  set c := min 1 ε.toReal with hcdef
  have hc : 0 < c := lt_min one_pos (ENNReal.toReal_pos hε.ne' hεt)
  refine ENNReal.tendsto_nhds_zero.2 fun b hb => ?_
  by_cases hbt : b = ⊤
  · exact Eventually.of_forall fun _ => hbt ▸ le_top
  have hb' : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbt
  obtain ⟨δ, hδ, hmod⟩ := limit_modulus hZ f hst (e := b.toReal * c) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun st hd => ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
  obtain ⟨hae, hle⟩ := hmod st.1 st.2 hd.1 hd.2
  have hsub : {ω | ε ≤ edist (pairing Z st.1 st.2 f ω) (pairing Z s t f ω)} ⊆
      {ω | ENNReal.ofReal c ≤
        ENNReal.ofReal (min 1 |pairing Z s t f ω - pairing Z st.1 st.2 f ω|)} := by
    intro ω hω
    change ε ≤ _ at hω
    change ENNReal.ofReal c ≤ _
    rw [edist_dist, Real.dist_eq, abs_sub_comm, ← ENNReal.ofReal_toReal hεt] at hω
    have h1 := (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 hω
    exact ENNReal.ofReal_le_ofReal (min_le_min_left 1 h1)
  calc P {ω | ε ≤ edist (pairing Z st.1 st.2 f ω) (pairing Z s t f ω)}
      ≤ (∫⁻ ω, ENNReal.ofReal (min 1 |pairing Z s t f ω - pairing Z st.1 st.2 f ω|) ∂P) /
          ENNReal.ofReal c :=
        (measure_mono hsub).trans (meas_ge_le_lintegral_div hae
          (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (b.toReal * c) / ENNReal.ofReal c := by gcongr
    _ = b := by
        rw [← ENNReal.ofReal_div_of_pos hc, mul_div_cancel_right₀ _ hc.ne',
          ENNReal.ofReal_toReal hbt]

end KPZ.SHF.LimitPointsProof
