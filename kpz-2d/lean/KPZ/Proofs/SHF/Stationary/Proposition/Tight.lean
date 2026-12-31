module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-!
# Proposition 4.1 of the SHF paper, Step 1: tightness of the initial measures

`paper-shf/sections/04-stationary.tex:136`: "a set of measures on `ℝ^d` whose masses on every ball
are bounded is relatively compact in the vague topology. The mass of the disk `B_q` under
`ν^{(k)}_t` is at most `2π e^{q²/2} ∫ p_1 dν^{(k)}_t`".

At the time `0` the normalisation `∫ p_{R²} dν^{(k)}_0 = 1` holds almost surely (`heatMass_initial`;
the height `H^{(k)}_0` is periodic, hence bounded), so the mass of every disk is bounded by a
deterministic constant (`measure_closedBall_le`). The finitely many `k` with a degenerate side
`L_k ≤ 0` are handled one at a time (`ν^{(k)}_0(K) < ∞` everywhere). This gives
`StationarySequence.Tight` for every length `R ≠ 0` (`tight`), so for every `θ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- The heat kernel is bounded below on a disk: `p_b(x) ≥ (2πb)⁻¹ e^{-q²/(2b)}` for `|x| ≤ q`. -/
theorem heatKernel_ge {b q : ℝ} (hb : 0 < b) {x : Plane} (hx : ‖x‖ ≤ q) :
    (2 * Real.pi * b)⁻¹ * Real.exp (-q ^ 2 / (2 * b)) ≤ heatKernel b x := by
  unfold heatKernel
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  gcongr

/-- The mass of a disk is bounded by the heat mass at its centre:
`μ(B̄_q) ≤ 2πb e^{q²/(2b)} ∫ p_b(-x) μ(dx)`. -/
public theorem measure_closedBall_le {b : ℝ} (hb : 0 < b) (q : ℝ) (μ : Measure Plane) :
    μ (Metric.closedBall 0 q) ≤
      ENNReal.ofReal (2 * Real.pi * b * Real.exp (q ^ 2 / (2 * b))) * heatMass b μ 0 := by
  set c : ℝ := (2 * Real.pi * b)⁻¹ * Real.exp (-q ^ 2 / (2 * b)) with hc
  have hc0 : 0 < c := by positivity
  have hmass : ENNReal.ofReal c * μ (Metric.closedBall 0 q) ≤ heatMass b μ 0 := by
    rw [heatMass, ← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) q
    · rw [indicator_of_mem hx, zero_sub]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx' : ‖-x‖ ≤ q := by
        rw [norm_neg]; simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      exact heatKernel_ge hb hx'
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hinv : ENNReal.ofReal (2 * Real.pi * b * Real.exp (q ^ 2 / (2 * b))) * ENNReal.ofReal c =
      1 := by
    rw [← ENNReal.ofReal_mul (by positivity), hc]
    have : 2 * Real.pi * b * Real.exp (q ^ 2 / (2 * b)) *
        ((2 * Real.pi * b)⁻¹ * Real.exp (-q ^ 2 / (2 * b))) = 1 := by
      have h1 : Real.exp (q ^ 2 / (2 * b)) * Real.exp (-q ^ 2 / (2 * b)) = 1 := by
        rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
      have h2 : (2 * Real.pi * b) * (2 * Real.pi * b)⁻¹ = 1 :=
        mul_inv_cancel₀ (by positivity)
      calc _ = ((2 * Real.pi * b) * (2 * Real.pi * b)⁻¹) *
            (Real.exp (q ^ 2 / (2 * b)) * Real.exp (-q ^ 2 / (2 * b))) := by ring
        _ = 1 := by rw [h1, h2, one_mul]
    rw [this, ENNReal.ofReal_one]
  calc μ (Metric.closedBall 0 q)
      = ENNReal.ofReal (2 * Real.pi * b * Real.exp (q ^ 2 / (2 * b))) * ENNReal.ofReal c *
          μ (Metric.closedBall 0 q) := by rw [hinv, one_mul]
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- The density `e^{H_t(x) - F_{R²}(H_0, 0)}` of the measures `ν_t`, jointly measurable. -/
public theorem measurable_heightDensity {Ω : Type*} [MeasurableSpace Ω] {H : ℝ → Ω → Height}
    (hH : ∀ t, Measurable (H t)) (R t : ℝ) :
    Measurable (fun p : Ω × Plane =>
      ENNReal.ofReal (Real.exp (H t p.1 p.2 - smoothedHeight (R ^ 2) (H 0 p.1) 0))) := by
  have hev : Measurable (fun p : Height × Plane => p.1 p.2) := continuous_eval.measurable
  have hsm : Measurable fun g : Height => smoothedHeight (R ^ 2) g 0 :=
    Foundations.maximiserMeasurable.1.comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have h1 : Measurable (fun p : Ω × Plane => H t p.1 p.2) :=
    hev.comp (((hH t).comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun p : Ω × Plane => smoothedHeight (R ^ 2) (H 0 p.1) 0) :=
    hsm.comp ((hH 0).comp measurable_fst)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (h1.sub h2))

/-- The mass `ν_t(A)` of a measurable set is a random variable. -/
public theorem measurable_heightMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ → Ω → Height} (hH : ∀ t, Measurable (H t)) (R t : ℝ) {A : Set Plane}
    (hA : MeasurableSet A) : Measurable (fun ω => heightMeasure H R t ω A) := by
  unfold heightMeasure
  simp_rw [withDensity_apply _ hA]
  exact (measurable_heightDensity hH R t).lintegral_prod_right'

/-- The measures `ν_t = e^{H_t - F_{R²}(H_0, 0)} dx` are random measures. -/
public theorem measurable_heightMeasure {Ω : Type*} [MeasurableSpace Ω] {H : ℝ → Ω → Height}
    (hH : ∀ t, Measurable (H t)) (R t : ℝ) : Measurable (heightMeasure H R t) :=
  Measure.measurable_of_measurable_coe _ fun _ hA => measurable_heightMeasure_apply hH R t hA

/-- The masses of compact sets under `ν_t` are finite. -/
theorem heightMeasure_compact_lt_top {Ω : Type*} (H : ℝ → Ω → Height) (R t : ℝ) (ω : Ω)
    {K : Set Plane} (hK : IsCompact K) : heightMeasure H R t ω K < ⊤ := by
  have : IsLocallyFiniteMeasure (heightMeasure H R t ω) := by
    unfold heightMeasure
    exact IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)
  exact hK.measure_lt_top

/-- The normalisation `∫ p_{R²}(-x) ν_0(dx) = 1`, almost surely, for a stationary solution on a
torus of positive side. -/
public theorem heatMass_initial {d v : ℝ} {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}
    (hH : IsStationarySolution η d v ξ P H) {R : ℝ} (hR : R ≠ 0) :
    ∀ᵐ ω ∂P, heatMass (R ^ 2) (heightMeasure H R 0 ω) 0 = 1 := by
  filter_upwards [UniformBoundsProof.bounded_ae hl hlt hH 0] with ω ⟨K, hK⟩
  unfold heightMeasure
  have hC : ∀ x, H 0 ω x ≤ K := fun x => (le_abs_self _).trans (hK x)
  rw [UniformBoundsProof.heatMass_withDensity (by positivity) (H 0 ω).continuous.measurable hC,
    sub_self, Real.exp_zero, ENNReal.ofReal_one]

/-- **Step 1, tightness** (`04-stationary.tex:136`): the laws of `ν^{(k)}_0` are tight, in the
sense of `StationarySequence.Tight`, for every length `R ≠ 0`. -/
public theorem tight {R : ℝ} (hR : R ≠ 0) (S : StationarySequence η R) : S.Tight := by
  intro K hK δ hδ
  obtain ⟨q, hq⟩ := hK.isBounded.subset_closedBall 0
  set c : ℝ := 2 * Real.pi * R ^ 2 * Real.exp (q ^ 2 / (2 * R ^ 2)) with hc
  have hR2 : 0 < R ^ 2 := by positivity
  -- the sides are eventually positive
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (S.tendsto_side.eventually (eventually_gt_atTop 0))
  -- for `k ≥ k₀`, `ν^{(k)}_0(K) ≤ c` almost surely
  have hlarge : ∀ k, k₀ ≤ k → S.P k {ω | ENNReal.ofReal c < S.measure k 0 ω K} = 0 := by
    intro k hk
    have hl : 0 < ENNReal.ofReal (S.side k) := ENNReal.ofReal_pos.2 (hk₀ k hk)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [heatMass_initial hl ENNReal.ofReal_lt_top (S.stationary k) hR] with ω hω
    simp only [not_lt]
    calc S.measure k 0 ω K ≤ S.measure k 0 ω (Metric.closedBall 0 q) := measure_mono hq
      _ ≤ ENNReal.ofReal c * heatMass (R ^ 2) (S.measure k 0 ω) 0 :=
          measure_closedBall_le hR2 q _
      _ = ENNReal.ofReal c := by
          rw [StationarySequence.measure, hω, mul_one]
  -- for each `k < k₀`, the mass is finite everywhere, so its tail tends to zero
  have hsmall : ∀ k, ∃ M : ℝ, S.P k {ω | ENNReal.ofReal M < S.measure k 0 ω K} ≤
      ENNReal.ofReal δ := by
    intro k
    have hmeas : Measurable (fun ω => S.measure k 0 ω K) :=
      measurable_heightMeasure_apply (S.stationary k).measurable R 0 hK.measurableSet
    have hanti : Antitone (fun n : ℕ => {ω | ENNReal.ofReal n < S.measure k 0 ω K}) := by
      intro n m hnm ω hω
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Nat.cast_le.2 hnm)) hω
    have hempty : (⋂ n : ℕ, {ω | ENNReal.ofReal n < S.measure k 0 ω K}) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      have hfin : S.measure k 0 ω K < ⊤ := heightMeasure_compact_lt_top (S.H k) R 0 ω hK
      obtain ⟨n, hn⟩ := exists_nat_gt (S.measure k 0 ω K).toReal
      refine ⟨n, ?_⟩
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal hn.le
    have ht := tendsto_measure_iInter_atTop (μ := S.P k)
      (fun n => (measurableSet_lt measurable_const hmeas).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
    exact ⟨n, hn⟩
  choose M hM using hsmall
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c + ∑ k ∈ Finset.range k₀, |M k|, fun k => ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range k₀, |M k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hk : k₀ ≤ k
  · refine (measure_mono fun ω hω => ?_).trans ((hlarge k hk).trans_le bot_le)
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hω
  · refine (measure_mono fun ω hω => ?_).trans (hM k)
    have hMk : M k ≤ c + ∑ k ∈ Finset.range k₀, |M k| := by
      have := Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (not_le.1 hk))
      linarith [le_abs_self (M k)]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hMk) hω

end KPZ.SHF.StationaryProof
