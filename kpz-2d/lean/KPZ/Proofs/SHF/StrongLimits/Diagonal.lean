module

public import KPZ.Statements.SHF.StrongLimits
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.LimitInstances
public import KPZ.Proofs.SHF.StrongLimits.Coupling
import KPZ.Proofs.SHF.StrongLimits.Torus
import KPZ.Proofs.SHF.StrongLimits.Flow
import KPZ.Proofs.SHF.StrongLimits.Modulus
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
public import KPZ.Proofs.Closed.FoundationsStationaryLaw
public import KPZ.Proofs.Closed.FoundationsStationarySolution
import KPZ.Proofs.Strong.Units
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Data.Rat.Encodable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem F(a) of the SHF paper at rational times: the diagonal sequence

Source: `paper-shf/sections/07-polymer.tex:160-162` (proof of Theorem F(a), first half): "Let
`𝐭_1, 𝐭_2, …` be the finite lists of pairs of dyadic times, and for each `i` let `d_i` be a metric
for the convergence in law on `C(ℝ⁴)^{n_i}`. ... By Lemma 7.3 we choose `v_k ≤ 1/k` and then
`L_k ≥ k 𝔯_{v_k}(T_k)` such that for these lists (e.diag) holds ... By [ALstrong, Theorem 8.1]
there are a subsequence and a strong limit `(𝓛, h)` such that `𝓛^{v_k,T_k,L_k}_{𝐭_i} → 𝓛_{𝐭_i}`
in law for every `i`. By (e.diag), along this subsequence `𝓛^{*,T_k}_{𝐭_i} → 𝓛_{𝐭_i}` in law for
every list of dyadic times."

Lean form. Rational times (`ratPair`, an enumeration of the rational ordered pairs) in place of
dyadic ones, and the prefix lists `(ratPair 0, …, ratPair (m-1))` in place of all lists (every
rational list is a projection of a prefix list). The metrics are those of
`TopologicalSpace.pseudoMetrizableSpacePseudoMetric` on the spaces of laws (Lévy–Prokhorov
metrizability). `v_k ≤ 1` suffices (the window of `ALstrong` Section 8.1). The torus noises are
read from the plane noise (`torusNoiseOf`). The sequence of `ALstrong` Theorem 8.1 is a
`StationaryScale`, with the stationary solution of `Foundations.stationarySolution`
(`stationaryOf`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.StrongLimitsProof

/-! ### The rational ordered pairs -/

/-- An enumeration of the rational ordered pairs of times (with repetitions). -/
@[expose] public noncomputable def ratPair (c : ℕ) : OrderedTimes :=
  match (Encodable.decode c : Option (ℚ × ℚ)) with
  | some q => if h : (q.1 : ℝ) < q.2 then ⟨((q.1 : ℝ), (q.2 : ℝ)), h⟩ else ⟨(0, 1), zero_lt_one⟩
  | none => ⟨(0, 1), zero_lt_one⟩

public theorem ratPair_encode (a b : ℚ) (h : (a : ℝ) < b) :
    ratPair (Encodable.encode (a, b)) = ⟨((a : ℝ), (b : ℝ)), h⟩ := by
  simp only [ratPair, Encodable.encodek]
  rw [dite_eq_left h]

/-! ### The prelimit sequences -/

/-- The kernel scale of `ALstrong` Section 8.1 on the space of a plane noise, with the torus noise
of side `L` read from the plane noise. -/
@[expose] public noncomputable def torusScale {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (L : ℝ) (hL : 8 ≤ L) (d v : ℝ) (hw : TwoSidedWindow 1 d v) (T : ℝ) : KernelScale 1 where
  Ωp := Ω
  mp := ‹_›
  Pp := P
  probPp := ‹_›
  ξp := ξ
  whiteP := hξ
  side := ENNReal.ofReal L
  side_ge := by
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
    exact ENNReal.ofReal_le_ofReal hL
  side_lt := ENNReal.ofReal_lt_top
  Ω := Ω
  m := ‹_›
  P := P
  probP := ‹_›
  ξ := torusNoiseOf (ENNReal.ofReal L) ξ
  white := isRegularWhiteNoise_torusNoiseOf hξ _
  d := d
  v := v
  window := hw
  T := T

/-- The stationary scale over a kernel scale, with the stationary solution of
`Foundations.stationarySolution` and its (unique) stationary law. -/
@[expose] public noncomputable def stationaryOf (η : Mollifier) (K : KernelScale 1) (hd : 0 < K.d)
    (hv : 0 ≤ K.v) (hdl : ENNReal.ofReal K.d ≤ K.side) : StationaryScale η 1 :=
  let h := (Foundations.stationarySolution η K.d K.v K.side hd hv hdl K.side_lt K.Ω K.P K.ξ
    K.white).1
  { toKernelScale := K
    H := h.choose
    stationary := h.choose_spec
    μ := K.P.map fun ω => center K.side (h.choose 0 ω)
    stationaryMeasure := h.choose_spec.law 0
    heightLaw := fun t => (Foundations.stationaryLaw η K.d K.v K.side hd hv hdl K.side_lt).unique
      (h.choose_spec.law t) (h.choose_spec.law 0) }

/-- The continuous slice of `ALstrong` is the torus `𝓛^{v,T,L}`, almost surely. -/
public theorem continuousSlice_torusScale_ae_eq (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {L : ℝ} (hL : 8 ≤ L) {d v : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hv : 0 ≤ v) (hw : TwoSidedWindow 1 d v) {T : ℝ} {st : OrderedTimes}
    (h : 2 < T * (st.1.2 - st.1.1)) :
    (torusScale P ξ hξ L hL d v hw T).continuousSlice η st =ᵐ[P]
      mollifiedLandscape η d v P ξ (torusNoiseOf (ENNReal.ofReal L) ξ) T st := by
  have hdl : ENNReal.ofReal d ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal (by linarith)
  have hζ := (isRegularWhiteNoise_torusNoiseOf hξ (ENNReal.ofReal L)).toIsWhiteNoise
  filter_upwards [mollifiedLandscape_ae_eq (η := η) (P := P) (ξ := ξ) hd hv hdl hζ T st]
    with ω hω
  rw [hω]
  have hc := continuous_heightFun (η := η) (P := P) (ξ := ξ) hd hv hdl hζ h ω
  have hf : (fun z : Plane × Plane =>
      (torusScale P ξ hξ L hL d v hw T).landscape η st.1.1 st.1.2 z.1 z.2 ω) =
      heightFun η d v P ξ (torusNoiseOf (ENNReal.ofReal L) ξ) T st ω :=
    funext fun z => (heightFun_eq_landscape η d v P ξ _ T st ω z.1 z.2).symm
  have hT : 2 ≤ (torusScale P ξ hξ L hL d v hw T).T * (st.1.2 - st.1.1) := h.le
  simp only [KernelScale.continuousSlice, heightLandscape, ite_eq_left hT, ite_eq_left h]
  have hc' : Continuous fun z : Plane × Plane =>
      (torusScale P ξ hξ L hL d v hw T).landscape η st.1.1 st.1.2 z.1 z.2 ω := hf ▸ hc
  rw [dite_eq_left hc']
  ext z
  rw [sliceOf_apply hc]
  exact congr_fun hf z

/-- The rescaled kernels of a reference limit point form a random element of `C(ℝ⁴)^n`. -/
public theorem aemeasurable_flowList (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hZ : IsRefLimitPoint η P Z₀)
    (T : ℝ) {n : ℕ} (st : Fin n → OrderedTimes) :
    AEMeasurable (fun ω i => flowLandscape P Z₀ T (st i) ω) P := by
  by_cases hT : 0 < T
  · obtain ⟨v, N, hv, hv0, -, hconv⟩ := Transfer.exists_refSeqLimit hZ
    exact (twoApprox_partFlow η v hv hv0 N Ω P Z₀ hZ hconv T hT n st).aemeasurable_limit
  · have he : (fun ω i => flowLandscape P Z₀ T (st i) ω) = fun _ _ => 0 := by
      funext ω i
      have : ¬ 2 < T * ((st i).1.2 - (st i).1.1) := by
        have := (st i).2
        nlinarith
      simp only [flowLandscape, ite_eq_right this]
    rw [he]
    exact aemeasurable_const

/-- The laws on `C(ℝ⁴)^m` with a metric for the convergence in law. -/
@[reducible] noncomputable def lawMetric (m : ℕ) :
    PseudoMetricSpace (ProbabilityMeasure (Fin m → KernelSlice)) :=
  haveI : TopologicalSpace.PseudoMetrizableSpace (Fin m → KernelSlice) := inferInstance
  haveI : TopologicalSpace.SeparableSpace (Fin m → KernelSlice) := inferInstance
  haveI : OpensMeasurableSpace (Fin m → KernelSlice) := inferInstance
  TopologicalSpace.pseudoMetrizableSpacePseudoMetric _

/-- **Theorem F(a) at rational times**: a subsequence and a strong limit such that
`𝓛^{*,T_k}` converges in law to `𝓛` jointly at the first `m` rational pairs, for every `m`. -/
public theorem exists_strongLimit_rational (η : Mollifier) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω) (hZ : IsRefLimitPoint η P Z₀)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (W : Ω' → Landscape × LimitHeight), IsStrongLimit η 1 P' W ∧
      ∀ m : ℕ, TendstoInDistribution
        (fun k ω (i : Fin m) => flowLandscape P Z₀ (T (φ k)) (ratPair i) ω) atTop
        (fun ω i => kernelSlice (W ω).1 (ratPair i)) (fun _ => P) P' := by
  obtain ⟨v, N, hv, hv0, -, hconv⟩ := Transfer.exists_refSeqLimit hZ
  let _ (m : ℕ) : PseudoMetricSpace (ProbabilityMeasure (Fin m → KernelSlice)) := lawMetric m
  let pre (m : ℕ) : Fin m → OrderedTimes := fun i => ratPair i
  let flowLaw (k m : ℕ) : ProbabilityMeasure (Fin m → KernelSlice) :=
    ⟨P.map (fun ω i => flowLandscape P Z₀ (T k) (pre m i) ω), inferInstance⟩
  let molLaw (k j m : ℕ) : ProbabilityMeasure (Fin m → KernelSlice) :=
    ⟨(N.P j).map (fun ω i => mollifiedLandscape η (refCutoff (v j)) (v j) (N.P j) (N.ξ j)
      (N.ξ j) (T k) (pre m i) ω), inferInstance⟩
  let torLaw (k j : ℕ) (L : ℝ) (m : ℕ) : ProbabilityMeasure (Fin m → KernelSlice) :=
    ⟨(N.P j).map (fun ω i => mollifiedLandscape η (refCutoff (v j)) (v j) (N.P j) (N.ξ j)
      (torusNoiseOf (ENNReal.ofReal L) (N.ξ j)) (T k) (pre m i) ω), inferInstance⟩
  have hv1 : ∀ᶠ j in atTop, v j ≤ 1 := hv0.eventually (ge_mem_nhds one_pos)
  -- Lemma 7.3(ii): the strengths
  have step1 : ∀ k : ℕ, ∃ j, v j ≤ 1 ∧ (0 < T k → ∀ m ≤ k,
      dist (molLaw k j m) (flowLaw k m) < 1 / ((k : ℝ) + 1)) := by
    intro k
    by_cases hTk : 0 < T k
    · have hev : ∀ m, ∀ᶠ j in atTop, dist (molLaw k j m) (flowLaw k m) < 1 / ((k : ℝ) + 1) :=
        fun m => Metric.tendsto_nhds.1
          (twoApprox_partFlow η v hv hv0 N Ω P Z₀ hZ hconv (T k) hTk m (pre m)).tendsto _
          (by positivity)
      obtain ⟨j, h1, h2⟩ := (hv1.and ((eventually_all_finset (Finset.range (k + 1))).2
        fun m _ => hev m)).exists
      exact ⟨j, h1, fun _ m hm => h2 m (Finset.mem_range.2 (Nat.lt_succ_of_le hm))⟩
    · obtain ⟨j, hj⟩ := hv1.exists
      exact ⟨j, hj, fun h => absurd h hTk⟩
  choose j hj1 hj using step1
  -- Lemma 7.3(i): the sides
  have step2 : ∀ k : ℕ, ∃ L : ℝ, 8 ≤ L ∧
      (k : ℝ) * growthRadius η (refCutoff (v (j k))) (v (j k)) (N.P (j k)) (N.ξ (j k)) (T k) ≤ L ∧
      (0 < T k → ∀ m ≤ k,
        dist (torLaw k (j k) L m) (molLaw k (j k) m) < 1 / ((k : ℝ) + 1)) := by
    intro k
    set w := v (j k)
    have hd : 0 < refCutoff w := Strong.starCutoff_pos w
    have hd1 : refCutoff w ≤ 1 := Strong.starCutoff_le_one (hv (j k))
    let Ls : ℕ → ℝ := fun n => (n : ℝ) + 8
    have hLs : Tendsto Ls atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hL8 : ∀ n, 8 ≤ Ls n := fun n => by
      simp only [Ls]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    by_cases hTk : 0 < T k
    · have hcpl : ∀ n (s t : ℝ), s < t → ∀ I : Set ℝ, IsActiveSet I → ∀ x y : Plane,
          restrictedMass η (refCutoff w) w (torusNoiseOf (ENNReal.ofReal (Ls n)) (N.ξ (j k))) I
              s t (Kernel.const (N.Ω (j k)) (Measure.dirac (x, y)))
              (Metric.closedBall 0 (Ls n / 4))
            =ᵐ[N.P (j k)] restrictedMass η (refCutoff w) w (N.ξ (j k)) I s t
              (Kernel.const (N.Ω (j k)) (Measure.dirac (x, y)))
              (Metric.closedBall 0 (Ls n / 4)) := by
        intro n s t _ I hI x y
        refine Filter.Eventually.of_forall fun ω => ?_
        have h := restrictedMass_torusNoiseOf (l := ENNReal.ofReal (Ls n)) (N.ξ (j k))
          (ENNReal.ofReal_pos.2 (by linarith [hL8 n])) ENNReal.ofReal_lt_top η hd (hv (j k)).le
          (ENNReal.ofReal_le_ofReal (by linarith [hL8 n])) s t hI x y ω
        rwa [ENNReal.toReal_ofReal (by linarith [hL8 n])] at h
      have hev : ∀ m, ∀ᶠ n in atTop,
          dist (torLaw k (j k) (Ls n) m) (molLaw k (j k) m) < 1 / ((k : ℝ) + 1) := by
        intro m
        have h := (twoApprox_partTorus η w (T k) (hv (j k)) (hj1 k) hTk (N.Ω (j k)) (N.P (j k))
          (N.ξ (j k)) (N.white (j k)) Ls hLs hL8
          (fun n => torusNoiseOf (ENNReal.ofReal (Ls n)) (N.ξ (j k)))
          (fun n => isRegularWhiteNoise_torusNoiseOf (N.white (j k)) _) hcpl m
          (pre m)).continuous_comp continuous_fst
        exact Metric.tendsto_nhds.1 h.tendsto _ (by positivity)
      obtain ⟨n, h1, h2⟩ := (((eventually_all_finset (Finset.range (k + 1))).2
        fun m _ => hev m).and (hLs.eventually_ge_atTop
          ((k : ℝ) * growthRadius η (refCutoff w) w (N.P (j k)) (N.ξ (j k)) (T k)))).exists
      exact ⟨Ls n, hL8 n, h2, fun _ m hm => h1 m (Finset.mem_range.2 (Nat.lt_succ_of_le hm))⟩
    · exact ⟨max 8 ((k : ℝ) * growthRadius η (refCutoff w) w (N.P (j k)) (N.ξ (j k)) (T k)),
        le_max_left _ _, le_max_right _ _, fun h => absurd h hTk⟩
  choose L hL8 hLr hL using step2
  -- the sequence of `ALstrong` Section 8.1
  have hd (k : ℕ) : 0 < refCutoff (v (j k)) := Strong.starCutoff_pos _
  have hd1 (k : ℕ) : refCutoff (v (j k)) ≤ 1 := Strong.starCutoff_le_one (hv (j k))
  let K : ℕ → KernelScale 1 := fun k => torusScale (N.P (j k)) (N.ξ (j k)) (N.white (j k)) (L k)
    (hL8 k) (refCutoff (v (j k))) (v (j k)) (Strong.starCutoff_twoSidedWindow (hv (j k)) (hj1 k))
    (T k)
  have hdl (k : ℕ) : ENNReal.ofReal (K k).d ≤ (K k).side :=
    ENNReal.ofReal_le_ofReal (show refCutoff (v (j k)) ≤ L k by linarith [hd1 k, hL8 k])
  let S : ℕ → StationaryScale η 1 := fun k => stationaryOf η (K k) (hd k) (hv (j k)).le (hdl k)
  have hA (k : ℕ) : 1 ≤ twoEndedGrowthSize η (refCutoff (v (j k))) (v (j k)) (N.P (j k))
      (N.ξ (j k)) (T k) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hS : IsJointScaling η (fun k => (S k).toKernelScale) := by
    refine ⟨hT, tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))⟩
    filter_upwards [hT.eventually_gt_atTop 0] with k hk
    have hrad : 0 < (K k).radius η := by
      change 0 < Real.sqrt (T k * twoEndedGrowthSize η (refCutoff (v (j k))) (v (j k))
        (N.P (j k)) (N.ξ (j k)) (T k))
      exact Real.sqrt_pos.2 (mul_pos hk (lt_of_lt_of_le one_pos (hA k)))
    change (k : ℝ) ≤ (ENNReal.ofReal (L k)).toReal / (K k).radius η
    rw [ENNReal.toReal_ofReal (by linarith [hL8 k]), le_div_iff₀ hrad]
    exact hLr k
  obtain ⟨φ, hφ, Ω', mΩ', P', hP', W, hW⟩ :=
    (strong_limit_exists_and_fixed_time_properties_holds η 1 le_rfl).1 S hS
  refine ⟨φ, hφ, Ω', mΩ', P', hP', W, ⟨S ∘ φ, hW⟩, fun m => ?_⟩
  have hlim := (hW.2.2 m 0 (pre m) Fin.elim0).continuous_comp continuous_fst
  have hTφ : Tendsto (fun k => T (φ k)) atTop atTop := hT.comp hφ.tendsto_atTop
  have hgood : ∀ᶠ k in atTop, ∀ i : Fin m, 2 < T (φ k) * ((pre m i).1.2 - (pre m i).1.1) := by
    refine eventually_all.2 fun i => ?_
    have hgap : 0 < (pre m i).1.2 - (pre m i).1.1 := sub_pos.2 (pre m i).2
    filter_upwards [hTφ.eventually_gt_atTop (3 / ((pre m i).1.2 - (pre m i).1.1))] with k hk
    rw [div_lt_iff₀ hgap] at hk
    linarith
  have htor : Tendsto (fun k => torLaw (φ k) (j (φ k)) (L (φ k)) m) atTop
      (𝓝 ⟨P'.map (fun ω i => kernelSlice (W ω).1 (pre m i)), inferInstance⟩) := by
    refine hlim.tendsto.congr' ?_
    filter_upwards [hgood] with k hk
    have hae : ∀ᵐ ω ∂(N.P (j (φ k))), ∀ i : Fin m,
        (K (φ k)).continuousSlice η (pre m i) ω = mollifiedLandscape η (refCutoff (v (j (φ k))))
          (v (j (φ k))) (N.P (j (φ k))) (N.ξ (j (φ k)))
          (torusNoiseOf (ENNReal.ofReal (L (φ k))) (N.ξ (j (φ k)))) (T (φ k)) (pre m i) ω :=
      ae_all_iff.2 fun i => continuousSlice_torusScale_ae_eq η (N.white (j (φ k))) (hL8 (φ k))
        (hd (φ k)) (hd1 (φ k)) (hv (j (φ k))).le _ (hk i)
    refine Subtype.ext (Measure.map_congr ?_)
    filter_upwards [hae] with ω hω
    funext i
    exact hω i
  refine ⟨fun k => aemeasurable_flowList η hZ (T (φ k)) (pre m), hlim.aemeasurable_limit, ?_⟩
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h0 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1)) +
      dist (torLaw (φ k) (j (φ k)) (L (φ k)) m)
        ⟨P'.map (fun ω i => kernelSlice (W ω).1 (pre m i)), inferInstance⟩) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).add
      (tendsto_iff_dist_tendsto_zero.1 htor)
    simpa only [mul_zero, add_zero] using this
  refine squeeze_zero' (Eventually.of_forall fun k => dist_nonneg) ?_ h0
  filter_upwards [eventually_ge_atTop m, hTφ.eventually_gt_atTop 0] with k hkm hTk
  have hk' : m ≤ φ k := hkm.trans (hφ.id_le k)
  have h1 := hj (φ k) hTk m hk'
  have h2 := hL (φ k) hTk m hk'
  have h3 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1)
  have h4 := dist_triangle4 (flowLaw (φ k) m) (molLaw (φ k) (j (φ k)) m)
    (torLaw (φ k) (j (φ k)) (L (φ k)) m)
    ⟨P'.map (fun ω i => kernelSlice (W ω).1 (pre m i)), inferInstance⟩
  have e1 := dist_comm (flowLaw (φ k) m) (molLaw (φ k) (j (φ k)) m)
  have e2 := dist_comm (molLaw (φ k) (j (φ k)) m) (torLaw (φ k) (j (φ k)) (L (φ k)) m)
  change dist (flowLaw (φ k) m) _ ≤ _
  linarith

end KPZ.SHF.StrongLimitsProof
