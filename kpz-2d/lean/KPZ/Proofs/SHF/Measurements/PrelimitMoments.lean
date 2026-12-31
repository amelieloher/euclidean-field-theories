module

public import KPZ.Defs.SHF.Stationary
import KPZ.Proofs.SHF.Measurements.IncrementBound
import KPZ.Proofs.SHF.Measurements.SeqFacts
import KPZ.Proofs.SHF.Measurements.Backward
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# The prelimit facts of Proposition 5.3: positivity and uniform moments, both futures

Source: `paper-shf/sections/05-coupling.tex:89-91` (Steps 1-2 of the proof of Proposition 5.3:
"by (e.unif.M) these variables are bounded in `L⁴`, uniformly in `k`", "since the limits are
positive"), with (e.unif.M) of Lemma 4.3 (`04-stationary.tex:69`).

For the data of Corollary 4.2 at any length `R₀` (the original units of a general `θ`), along a
subsequence tending to infinity:
* `prelimit_pos`: for large `k`, the heat masses `∫ p_b(y - x) ν^{(k),i}_t(dx)` of both futures
  are a.s. positive and finite (the heights on the torus are bounded);
* `prelimit_moments`: `E|F_b(ν^{(k),i}_t, y)|⁴` is bounded for large `k`, for every real `t`.

Both futures start from `H₀ = H^{(k)}_0` and are driven by the noises `ξ` and `ξ'`, each
independent of `H₀` after time `0` (`indep_start_second`). For `t ≥ 0` the bound is
`start_increment_bound` in the window `𝔉(1 + |log R₀|/(2π))`, which contains `(ε_k, v_k)` once
`v_k ≤ 1`; for `t < 0` both futures are `H^{(k)}_t` and the bound is `backward_increment_le`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

open Foundations UniformBoundsProof

variable {η : Mollifier} {R₀ : ℝ}

/-- The second future at nonnegative times is the flow of `H₀` by the second noise. -/
theorem H2_eq_flow (S : TwoFutureSequence η R₀) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ω : S.Ω k) :
    S.H2 k t ω = flow η (S.eps k) (S.v k) (S.ξ' k) 0 t (S.H k 0 ω) ω := by
  unfold TwoFutureSequence.H2
  rcases ht.eq_or_lt with rfl | ht
  · simp only [le_refl, ↓reduceIte, FlowProof.flow_diagonal]
  · simp only [not_le.2 ht, ↓reduceIte]

/-- The second future at nonpositive times is the stationary height. -/
theorem H2_of_nonpos (S : TwoFutureSequence η R₀) (k : ℕ) {t : ℝ} (ht : t ≤ 0) (ω : S.Ω k) :
    S.H2 k t ω = S.H k t ω := by
  unfold TwoFutureSequence.H2
  simp only [ht, ↓reduceIte]

theorem heightMeasure_H2_of_nonpos (S : TwoFutureSequence η R₀) (k : ℕ) {t : ℝ} (ht : t ≤ 0)
    (ω : S.Ω k) : heightMeasure (S.H2 k) R₀ t ω = S.measure k t ω := by
  simp only [heightMeasure, StationarySequence.measure, H2_of_nonpos S k ht,
    H2_of_nonpos S k le_rfl]

/-- The start `H₀` is independent of the second noise. -/
theorem indep_start_second (S : TwoFutureSequence η R₀) (k : ℕ) :
    Indep (MeasurableSpace.comap (S.H k 0) inferInstance)
      (noiseSigma (S.ξ' k) (Ici 0 ×ˢ univ)) (S.P k) := by
  obtain ⟨φ₀, hm, he⟩ := (S.stationary k).past 0
  have hH : S.H k 0 =ᵐ[S.P k] φ₀ := (center_initial (S.stationary k)).symm.trans he
  have hle : MeasurableSpace.comap φ₀ inferInstance ≤ noiseSigma (S.ξ k) univ :=
    (measurable_iff_comap_le.mp hm).trans (Regional.noiseSigma_mono (subset_univ _))
  set M := noiseSigma (S.ξ' k) (Ici (0 : ℝ) ×ˢ (univ : Set Plane))
  have hi : Indep (MeasurableSpace.comap φ₀ inferInstance) M (S.P k) :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left (S.indep' k).symm hle)
      (Regional.noiseSigma_mono (subset_univ _))
  have hid : MeasurableSpace.comap (id : S.Ω k → S.Ω k) M = M := MeasurableSpace.comap_id
  have hp : @IndepFun (S.Ω k) Height (S.Ω k) _ _ M φ₀ id (S.P k) := by
    change Indep (MeasurableSpace.comap φ₀ inferInstance)
      (MeasurableSpace.comap (id : S.Ω k → S.Ω k) M) (S.P k)
    rw [hid]
    exact hi
  have hp' : @IndepFun (S.Ω k) Height (S.Ω k) _ _ M (S.H k 0) id (S.P k) :=
    hp.congr hH.symm EventuallyEq.rfl
  change Indep (MeasurableSpace.comap (S.H k 0) inferInstance)
    (MeasurableSpace.comap (id : S.Ω k → S.Ω k) M) (S.P k) at hp'
  rwa [hid] at hp'

/-- The heat mass of `e^{h - c} dx` for a bounded `h` is positive and finite. -/
theorem heatMass_toReal_pos {b : ℝ} (hb : 0 < b) {h : Height} {K : ℝ} (hK : ∀ x, |h x| ≤ K)
    (c : ℝ) (y : Plane) :
    0 < (heatMass b (volume.withDensity fun x => ENNReal.ofReal (Real.exp (h x - c))) y).toReal := by
  rw [heatMass_withDensity hb h.continuous.measurable (fun x => (le_abs_self _).trans (hK x)) c y,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact Real.exp_pos _

/-- On a torus of side `≥ 8` with `ε ≤ 1`, the second future is almost surely bounded. -/
theorem H2_bounded (S : TwoFutureSequence η R₀) {k : ℕ} (hside : 8 ≤ S.side k)
    (heps : S.eps k ≤ 1) (t : ℝ) : ∀ᵐ ω ∂S.P k, ∃ K : ℝ, ∀ x, |S.H2 k t ω x| ≤ K := by
  have hl8 : (8 : ℝ≥0∞) ≤ ENNReal.ofReal (S.side k) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hside
  have hl0 : 0 < ENNReal.ofReal (S.side k) := lt_of_lt_of_le (by norm_num) hl8
  have hlt : ENNReal.ofReal (S.side k) < ⊤ := ENNReal.ofReal_lt_top
  rcases le_or_gt t 0 with ht | ht
  · filter_upwards [bounded_ae hl0 hlt (S.stationary k) t] with ω hω
    simpa only [H2_of_nonpos S k ht] using hω
  · have hdl : ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hfb := (flowBasic η (S.eps k) (S.v k) _ (S.eps_pos k) (S.v_pos k).le hdl hlt (S.Ω k)
      (S.P k) (S.ξ' k) (S.white' k) 0 t ht.le).2.2.1
    filter_upwards [hfb, periodic_ae hl0 hlt (S.stationary k) 0] with ω hω hp
    rw [H2_eq_flow S k ht.le]
    exact Tools.bounded_of_periodic hl0 hlt (hω _ hp).1

/-- **Positivity of the prelimit heat masses**, both futures, for large `k`. -/
theorem prelimit_pos (S : TwoFutureSequence η R₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ k in atTop, ∀ t (b : ℝ) y, 0 < b →
      (∀ᵐ ω ∂S.P (φ k), 0 < (heatMass b (S.measure (φ k) t ω) y).toReal) ∧
      ∀ᵐ ω ∂S.P (φ k), 0 < (heatMass b (heightMeasure (S.H2 (φ k)) R₀ t ω) y).toReal := by
  filter_upwards [eventually_facts S.toStationarySequence hφ one_pos] with k hk
  intro t b y hb
  obtain ⟨-, heps, hside⟩ := hk
  rw [min_self] at heps
  rw [max_self, mul_one] at hside
  have hl0 : 0 < ENNReal.ofReal (S.side (φ k)) := ENNReal.ofReal_pos.2 (by linarith)
  refine ⟨?_, ?_⟩
  · filter_upwards [bounded_ae hl0 ENNReal.ofReal_lt_top (S.stationary (φ k)) t] with ω ⟨K, hK⟩
    exact heatMass_toReal_pos hb hK _ y
  · filter_upwards [H2_bounded S hside heps t] with ω ⟨K, hK⟩
    unfold heightMeasure
    rw [H2_of_nonpos S _ le_rfl]
    exact heatMass_toReal_pos hb hK _ y

/-- `E|f|⁴ ≤ C⁴` from `‖f‖₄ ≤ C`. -/
theorem lintegral_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (h : eLpNorm f (ENNReal.ofReal 4) μ ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 4 ∂μ ≤ ENNReal.ofReal (C ^ 4) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)] at h
  have h4 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 4)
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)] at h4
  have e : ∀ x : ℝ≥0∞, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [e] at h4
  rwa [show C ^ (4 : ℝ) = C ^ 4 by norm_cast] at h4

/-- `‖X - N‖₄ ≤ 3K` and the fourth moment, for `‖X‖₄ ≤ 2K`, `‖N‖₄ ≤ K`. -/
theorem lintegral_pow_four_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f X N : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : f =ᵐ[μ] X - N)
    (hXm : AEStronglyMeasurable X μ) (hNm : AEStronglyMeasurable N μ)
    (hX : eLpNorm X (ENNReal.ofReal 4) μ ≤ ENNReal.ofReal (2 * K))
    (hN : eLpNorm N (ENNReal.ofReal 4) μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 4 ∂μ ≤ ENNReal.ofReal ((3 * K) ^ 4) := by
  refine lintegral_pow_four_le ((hXm.sub hNm).congr hf.symm) (by positivity) ?_
  rw [eLpNorm_congr_ae hf]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (eLpNorm_sub_le hp1).trans ?_
  calc eLpNorm X (ENNReal.ofReal 4) μ + eLpNorm N (ENNReal.ofReal 4) μ
      ≤ ENNReal.ofReal (2 * K) + ENNReal.ofReal K := add_le_add hX hN
    _ = ENNReal.ofReal (3 * K) := by
        rw [← ENNReal.ofReal_add (by positivity) hK]; ring_nf

/-- **Uniform fourth moments of the prelimit `F_b(ν^{(k),i}_t, y)`**, both futures, every real
`t`, for large `k` ((e.unif.M) at a general length `R₀`). -/
theorem prelimit_moments (S : TwoFutureSequence η R₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (t b : ℝ) (y : Plane) (hb : 0 < b) : ∃ M : ℝ, ∀ᶠ k in atTop,
      (∫⁻ ω, ‖measureHeight b (S.measure (φ k) t ω) y‖ₑ ^ 4 ∂S.P (φ k) ≤ ENNReal.ofReal M) ∧
      ∫⁻ ω, ‖measureHeight b (heightMeasure (S.H2 (φ k)) R₀ t ω) y‖ₑ ^ 4 ∂S.P (φ k) ≤
        ENNReal.ofReal M := by
  have hR₀ := length_pos S.toStationarySequence
  have hC₀ : 1 ≤ 1 + |Real.log R₀| / (2 * Real.pi) := le_add_of_nonneg_right (by positivity)
  set B := max (max (max b b⁻¹) (max (R₀ ^ 2) (R₀ ^ 2)⁻¹)) (max (max |t| ‖y‖) 1) with hBdef
  have hB : 1 ≤ B := le_max_of_le_right (le_max_right _ _)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hin : ∀ c : ℝ, 0 < c → c ≤ B → c⁻¹ ≤ B → B⁻¹ ≤ c ∧ c ≤ B := fun c hc h1 h2 =>
    ⟨by rw [inv_le_comm₀ hB0 hc]; exact h2, h1⟩
  have hbB := hin b hb (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
    (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  have hRB := hin (R₀ ^ 2) (by positivity)
    (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  have h1B := hin 1 one_pos hB (by rw [inv_one]; exact hB)
  have htB : |t| ≤ B := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have hyB : ‖y‖ ≤ B := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have h0B : ‖(0 : Plane)‖ ≤ B := by rw [norm_zero]; exact hB0.le
  obtain ⟨K, hK, hbound⟩ := start_increment_bound η hC₀ hB (p := 4) (by norm_num)
  refine ⟨(3 * K) ^ 4, ?_⟩
  filter_upwards [eventually_facts S.toStationarySequence hφ one_pos] with k hk
  obtain ⟨hv, heps, hside⟩ := hk
  rw [min_self] at heps
  rw [max_self, mul_one] at hside
  set m := φ k
  have hl8 : (8 : ℝ≥0∞) ≤ ENNReal.ofReal (S.side m) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hside
  have hl0 : 0 < ENNReal.ofReal (S.side m) := lt_of_lt_of_le (by norm_num) hl8
  have hlt : ENNReal.ofReal (S.side m) < ⊤ := ENNReal.ofReal_lt_top
  have hdl : ENNReal.ofReal (S.eps m) ≤ ENNReal.ofReal (S.side m) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hw := window_of_v_le S.toStationarySequence hv
  have hH := S.stationary m
  set μ := (S.P m).map (S.H m 0) with hμdef
  have hμ : IsStationaryLaw η (S.eps m) (S.v m) (ENNReal.ofReal (S.side m)) μ := by
    have h := hH.law 0
    rwa [Measure.map_congr (center_initial hH)] at h
  -- the bound from the start `H₀`, for either noise
  have gen : ∀ ζ : NoiseSpace (ENNReal.ofReal (S.side m)) → S.Ω m → ℝ,
      IsRegularWhiteNoise _ ζ (S.P m) →
      Indep (MeasurableSpace.comap (S.H m 0) inferInstance) (noiseSigma ζ (Ici 0 ×ˢ univ))
        (S.P m) →
      ∀ (b' s : ℝ) (y' : Plane), B⁻¹ ≤ b' → b' ≤ B → 0 ≤ s → s ≤ B → ‖y'‖ ≤ B →
      eLpNorm (fun ω => smoothedHeight b' (flow η (S.eps m) (S.v m) ζ 0 s (S.H m 0 ω) ω) y' -
        smoothedHeight 1 (S.H m 0 ω) 0) (ENNReal.ofReal 4) (S.P m) ≤ ENNReal.ofReal K :=
    fun ζ hζ hind b' s y' h1 h2 h3 h4 h5 => hbound _ _ hw _ hl8 hlt hdl _ (S.P m) ζ hζ μ hμ
      (S.H m 0) (hH.measurable 0) rfl hind b' s y' h1 h2 h3 h4 h5
  have hind1 := indep_initial (S.white m) hH
  have gen0 : ∀ (b' : ℝ) (y' : Plane), B⁻¹ ≤ b' → b' ≤ B → ‖y'‖ ≤ B →
      eLpNorm (fun ω => smoothedHeight b' (S.H m 0 ω) y' - smoothedHeight 1 (S.H m 0 ω) 0)
        (ENNReal.ofReal 4) (S.P m) ≤ ENNReal.ofReal K := fun b' y' h1 h2 h5 => by
    simpa only [FlowProof.flow_diagonal] using
      gen (S.ξ m) (S.white m) hind1 b' 0 y' h1 h2 le_rfl hB0.le h5
  have hN := gen0 (R₀ ^ 2) 0 hRB.1 hRB.2 h0B
  -- the first future, at every time `s` with `|s| ≤ B`
  have hX1 : ∀ s : ℝ, |s| ≤ B → eLpNorm (fun ω => smoothedHeight b (S.H m s ω) y -
      smoothedHeight 1 (S.H m 0 ω) 0) (ENNReal.ofReal 4) (S.P m) ≤ ENNReal.ofReal (2 * K) := by
    intro s hs
    have hK2 : ENNReal.ofReal K ≤ ENNReal.ofReal (2 * K) := ENNReal.ofReal_le_ofReal (by linarith)
    rcases le_or_gt 0 s with h0 | h0
    · rw [eLpNorm_congr_ae ((carry_ae hH h0).mono fun ω hω =>
        congrArg (fun G : Height => smoothedHeight b G y - smoothedHeight 1 (S.H m 0 ω) 0) hω)]
      exact (gen (S.ξ m) (S.white m) hind1 b s y hbB.1 hbB.2 h0 ((le_abs_self s).trans hs)
        hyB).trans hK2
    · obtain ⟨m', -, hm'⟩ := stationaryLaw η (S.eps m) (S.v m) _ (S.eps_pos m)
        (S.v_pos m).le hdl hlt
      have hlaw : ∀ s', (S.P m).map (fun ω => center _ (S.H m s' ω)) = μ := fun s' =>
        (hm' _ (hH.law s')).trans (hm' μ hμ).symm
      have hB' : eLpNorm (fun ω => smoothedHeight 1 (S.H m (-s) ω) 0 -
          smoothedHeight 1 (S.H m 0 ω) 0) (ENNReal.ofReal 4) (S.P m) ≤ ENNReal.ofReal K := by
        rw [eLpNorm_congr_ae ((carry_ae hH (neg_nonneg.2 h0.le)).mono fun ω hω =>
          congrArg (fun G : Height => smoothedHeight 1 G 0 - smoothedHeight 1 (S.H m 0 ω) 0) hω)]
        exact gen (S.ξ m) (S.white m) hind1 1 (-s) 0 h1B.1 h1B.2 (neg_nonneg.2 h0.le)
          ((neg_le_abs s).trans hs) h0B
      have := backward_increment_le (S.white m) (S.eps_pos m) (S.v_pos m).le hdl hlt hμ hH
        hlaw (t := s) b hb y (p := ENNReal.ofReal 4)
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
        (gen0 b y hbB.1 hbB.2 hyB) hB'
      rwa [← ENNReal.ofReal_add hK.le hK.le, ← two_mul] at this
  -- `F_b(ν_s, y)` in terms of the heights
  have hF : ∀ (G : ℝ → S.Ω m → Height) (s : ℝ), (∀ᵐ ω ∂S.P m, ∃ C : ℝ, ∀ x, |G s ω x| ≤ C) →
      (fun ω => measureHeight b (heightMeasure G R₀ s ω) y) =ᵐ[S.P m]
        fun ω => smoothedHeight b (G s ω) y - smoothedHeight (R₀ ^ 2) (G 0 ω) 0 := by
    intro G s hG
    filter_upwards [hG] with ω ⟨C, hC⟩
    exact measureHeight_withDensity hb (G s ω).continuous.measurable
      (fun x => (le_abs_self _).trans (hC x)) _ y
  have hsplit : ∀ (G : ℝ → S.Ω m → Height) (s : ℝ), (∀ ω, G 0 ω = S.H m 0 ω) →
      (∀ᵐ ω ∂S.P m, ∃ C : ℝ, ∀ x, |G s ω x| ≤ C) →
      (fun ω => measureHeight b (heightMeasure G R₀ s ω) y) =ᵐ[S.P m]
        (fun ω => smoothedHeight b (G s ω) y - smoothedHeight 1 (S.H m 0 ω) 0) -
        fun ω => smoothedHeight (R₀ ^ 2) (S.H m 0 ω) 0 - smoothedHeight 1 (S.H m 0 ω) 0 := by
    intro G s h0 hG
    filter_upwards [hF G s hG] with ω hω
    rw [hω, h0]
    simp only [Pi.sub_apply]
    ring
  have hsm := Foundations.maximiserMeasurable.1
  have hsH {G : S.Ω m → Height} (hG : Measurable G) (c : ℝ) (z : Plane) :
      Measurable fun ω => smoothedHeight c (G ω) z :=
    hsm.comp ((measurable_const.prodMk hG).prodMk measurable_const)
  have hNm : AEStronglyMeasurable (fun ω => smoothedHeight (R₀ ^ 2) (S.H m 0 ω) 0 -
      smoothedHeight 1 (S.H m 0 ω) 0) (S.P m) :=
    ((hsH (hH.measurable 0) (R₀ ^ 2) 0).sub (hsH (hH.measurable 0) 1 0)).aestronglyMeasurable
  have hbd1 := bounded_ae hl0 hlt hH t
  have h1 := lintegral_pow_four_sub_le hK.le (hsplit (S.H m) t (fun _ => rfl) hbd1)
    ((hsH (hH.measurable t) b y).sub (hsH (hH.measurable 0) 1 0)).aestronglyMeasurable hNm
    (hX1 t htB) hN
  refine ⟨h1, ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · simp only [heightMeasure_H2_of_nonpos S m ht]
    exact h1
  · have hX2 : eLpNorm (fun ω => smoothedHeight b (S.H2 m t ω) y -
        smoothedHeight 1 (S.H m 0 ω) 0) (ENNReal.ofReal 4) (S.P m) ≤ ENNReal.ofReal (2 * K) := by
      simp only [H2_eq_flow S m ht.le]
      exact (gen (S.ξ' m) (S.white' m) (indep_start_second S m) b t y hbB.1 hbB.2 ht.le
        ((le_abs_self t).trans htB) hyB).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hfm : Measurable fun ω => flow η (S.eps m) (S.v m) (S.ξ' m) 0 t (S.H m 0 ω) ω :=
      StationaryProof.measurable_random_flow (η := η) (S.eps_pos m) (S.v_pos m).le hdl
        (S.white' m) ht.le (hH.measurable 0)
    have hX2m : AEStronglyMeasurable (fun ω => smoothedHeight b (S.H2 m t ω) y -
        smoothedHeight 1 (S.H m 0 ω) 0) (S.P m) := by
      simp only [H2_eq_flow S m ht.le]
      exact ((hsH hfm b y).sub (hsH (hH.measurable 0) 1 0)).aestronglyMeasurable
    exact lintegral_pow_four_sub_le hK.le (hsplit (S.H2 m) t (H2_of_nonpos S m le_rfl)
      (H2_bounded S hside heps t)) hX2m hNm hX2 hN

end KPZ.SHF.MeasurementsProof
