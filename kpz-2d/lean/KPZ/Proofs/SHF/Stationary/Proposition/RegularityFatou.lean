module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# Proposition 4.1 of the SHF paper, Step 2: Fatou's lemma for logarithms under convergence in law

`paper-shf/sections/04-stationary.tex:138` (Step 2): "By (e.unif.M) the variables
`F_b(ν^{(k)}_0, y)` are bounded in every `L^p`, uniformly in `k`. So the limit is positive almost
surely, `F_b(ν^{(k)}_0, y) → F_b(ν_0, y)` in law, and the bound on its norm follows by Fatou's
lemma."

* `lintegral_le_liminf_of_tendstoInDistribution`: Fatou's lemma under convergence in law, for a
  continuous `f ≥ 0` (copied from `PolymerProof.lintegral_le_liminf_of_tendsto`, a public lemma of
  `Polymer/FixedGaps.lean`, to keep the imports narrow).
* `logCut M p x = min(M, |log(max x e^{-M})|)^p`: a continuous truncation of `|log x|^p`, equal to
  `min(M, |log x|)^p` for `x > 0` and to `M^p` at `x = 0`.
* `fatou_log`: if `X_k → Y` in law, `X_k > 0` almost surely, `Y ≥ 0`, and eventually
  `‖log X_k‖_p ≤ C`, then `Y > 0` almost surely and `‖log Y‖_p ≤ C`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

section Fatou

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E]
  {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ∀ k, Ωk k → E} {Y : Ω' → E}

/-- **Fatou under convergence in law**, for a continuous `f ≥ 0`. -/
public theorem lintegral_le_liminf_of_tendstoInDistribution
    (h : TendstoInDistribution X atTop Y Pk Q) {f : E → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) :
    ∫⁻ ω, ENNReal.ofReal (f (Y ω)) ∂Q ≤
      liminf (fun k => ∫⁻ ω, ENNReal.ofReal (f (X k ω)) ∂Pk k) atTop := by
  have hmY := h.aemeasurable_limit
  have hmX := h.forall_aemeasurable
  have hfm : Measurable fun g => ENNReal.ofReal (f g) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  have key := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := Q.map Y) (μs := fun k => (Pk k).map (X k)) hf hf0 (fun G hG => by
      rw [Measure.map_apply_of_aemeasurable hmY hG.measurableSet]
      simp_rw [Measure.map_apply_of_aemeasurable (hmX _) hG.measurableSet]
      exact KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_liminf h hG)
  rw [lintegral_map' hfm.aemeasurable hmY] at key
  simpa only [lintegral_map' hfm.aemeasurable (hmX _)] using key

end Fatou

/-- The truncation `min(M, |log(max x e^{-M})|)^p` of `|log x|^p`. -/
public noncomputable def logCut (M p x : ℝ) : ℝ :=
  min M |Real.log (max x (Real.exp (-M)))| ^ p

public theorem continuous_logCut (M : ℝ) {p : ℝ} (hp : 0 ≤ p) : Continuous (logCut M p) := by
  unfold logCut
  refine (Real.continuous_rpow_const hp).comp (continuous_const.min ?_)
  refine continuous_abs.comp ?_
  refine (continuous_id.max continuous_const).log fun x => ?_
  exact (lt_max_of_lt_right (Real.exp_pos _)).ne'

public theorem logCut_nonneg {M p : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ logCut M p x :=
  Real.rpow_nonneg (le_min hM (abs_nonneg _)) _

/-- `min(M, |log(max x e^{-M})|) ≤ |log x|` for `x > 0`. -/
theorem min_log_max_le {M x : ℝ} (hx : 0 < x) :
    min M |Real.log (max x (Real.exp (-M)))| ≤ |Real.log x| := by
  rcases le_total (Real.exp (-M)) x with h | h
  · rw [max_eq_left h]
    exact min_le_right _ _
  · rw [max_eq_right h, Real.log_exp]
    refine (min_le_left _ _).trans ?_
    have : Real.log x ≤ -M := by
      rw [← Real.log_exp (-M)]
      exact Real.log_le_log hx h
    exact (show M ≤ -Real.log x by linarith).trans (neg_le_abs _)

public theorem logCut_le {M p x : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) (hx : 0 < x) :
    logCut M p x ≤ |Real.log x| ^ p :=
  Real.rpow_le_rpow (le_min hM (abs_nonneg _)) (min_log_max_le hx) hp

public theorem logCut_zero {M p : ℝ} (hM : 0 ≤ M) : logCut M p 0 = M ^ p := by
  unfold logCut
  rw [max_eq_right (Real.exp_pos _).le, Real.log_exp, abs_neg, abs_of_nonneg hM, min_self]

public theorem logCut_of_le {M p x : ℝ} (hx : 0 < x) (hM : |Real.log x| ≤ M) :
    logCut M p x = |Real.log x| ^ p := by
  unfold logCut
  have h : Real.exp (-M) ≤ x := by
    rw [← Real.exp_log hx]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log x)])
  rw [max_eq_left h, min_eq_right hM]

/-- `|log y|^p ≤ logCut M p y` when `|log y| ≤ M`, for every real `y`. -/
public theorem logCut_ge {M p y : ℝ} (hp : 0 ≤ p) (hM : |Real.log y| ≤ M) :
    |Real.log y| ^ p ≤ logCut M p y := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  rcases le_or_gt (Real.exp (-M)) y with h | h
  · have hy : 0 < y := (Real.exp_pos _).trans_le h
    rw [logCut_of_le hy hM]
  · unfold logCut
    rw [max_eq_right h.le, Real.log_exp, abs_neg, abs_of_nonneg hM0, min_self]
    exact Real.rpow_le_rpow (abs_nonneg _) hM hp

section FatouLog

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ∀ k, Ωk k → ℝ} {Y : Ω' → ℝ}

/-- `‖log X‖_p^p` as a lower integral. -/
theorem lintegral_log_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {Z : Ω₀ → ℝ}
    (hZ : AEMeasurable Z μ) {p C : ℝ} (hp : 1 ≤ p)
    (hb : eLpNorm (fun ω => Real.log (Z ω)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ‖Real.log (Z ω)‖ₑ ^ p ∂μ ≤ ENNReal.ofReal C ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm : AEStronglyMeasurable (fun ω => Real.log (Z ω)) μ :=
    (Real.measurable_log.comp_aemeasurable hZ).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le] at hb
  calc ∫⁻ ω, ‖Real.log (Z ω)‖ₑ ^ p ∂μ
      = ((∫⁻ ω, ‖Real.log (Z ω)‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C ^ p := ENNReal.rpow_le_rpow hb hp0.le

/-- `ofReal (logCut M p x) ≤ ‖log x‖ₑ ^ p` for `x > 0`. -/
theorem ofReal_logCut_le {M p x : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) (hx : 0 < x) :
    ENNReal.ofReal (logCut M p x) ≤ ‖Real.log x‖ₑ ^ p := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]
  exact ENNReal.ofReal_le_ofReal (logCut_le hM hp hx)

/-- **Fatou's lemma for logarithms under convergence in law.** If `X_k → Y` in law, `X_k > 0`
almost surely, `Y ≥ 0`, and eventually `‖log X_k‖_p ≤ C`, then `Y > 0` almost surely and
`‖log Y‖_p ≤ C`. -/
public theorem fatou_log (h : TendstoInDistribution X atTop Y Pk Q) (hY : ∀ ω, 0 ≤ Y ω)
    (hX : ∀ᶠ k in atTop, ∀ᵐ ω ∂Pk k, 0 < X k ω) {p C : ℝ} (hp : 1 ≤ p)
    (hb : ∀ᶠ k in atTop,
      eLpNorm (fun ω => Real.log (X k ω)) (ENNReal.ofReal p) (Pk k) ≤ ENNReal.ofReal C) :
    (∀ᵐ ω ∂Q, 0 < Y ω) ∧
      eLpNorm (fun ω => Real.log (Y ω)) (ENNReal.ofReal p) Q ≤ ENNReal.ofReal C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set K := ENNReal.ofReal C ^ p with hK
  have hKt : K < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hmY := h.aemeasurable_limit
  -- the truncated bound
  have hcut : ∀ M : ℝ, 0 ≤ M → ∫⁻ ω, ENNReal.ofReal (logCut M p (Y ω)) ∂Q ≤ K := by
    intro M hM
    refine (lintegral_le_liminf_of_tendstoInDistribution h (continuous_logCut M hp0.le)
      (fun x => logCut_nonneg hM x)).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hX, hb] with k hXk hbk
    refine (lintegral_mono_ae ?_).trans (lintegral_log_le (h.forall_aemeasurable k) hp hbk)
    filter_upwards [hXk] with ω hω
    exact ofReal_logCut_le hM hp0.le hω
  have hmc : ∀ M : ℝ, AEMeasurable (fun ω => ENNReal.ofReal (logCut M p (Y ω))) Q := fun M =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_logCut M hp0.le).measurable.comp_aemeasurable hmY)
  -- positivity
  have hzero : Q {ω | Y ω = 0} = 0 := by
    have hn : ∀ n : ℕ, 1 ≤ n → (n : ℝ≥0∞) * Q {ω | Y ω = 0} ≤ K := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine le_trans ?_ (hcut n (Nat.cast_nonneg n))
      refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (hmc n) (n : ℝ≥0∞))
      refine mul_le_mul' le_rfl (measure_mono fun ω hω => ?_)
      change Y ω = 0 at hω
      change (n : ℝ≥0∞) ≤ ENNReal.ofReal (logCut n p (Y ω))
      rw [hω, logCut_zero (Nat.cast_nonneg n), ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_one_le hn1 hp)
    by_contra hne
    have ht : Tendsto (fun n : ℕ => (n : ℝ≥0∞) * Q {ω | Y ω = 0}) atTop (𝓝 ⊤) := by
      have := ENNReal.Tendsto.mul_const (b := Q {ω | Y ω = 0})
        ENNReal.tendsto_nat_nhds_top (Or.inl ENNReal.top_ne_zero)
      rwa [ENNReal.top_mul hne] at this
    obtain ⟨n, hlt, hge⟩ := ((ht.eventually (lt_mem_nhds hKt)).and (eventually_ge_atTop 1)).exists
    exact absurd (hn n hge) (not_le.2 hlt)
  have hpos : ∀ᵐ ω ∂Q, 0 < Y ω := by
    have : ∀ᵐ ω ∂Q, Y ω ≠ 0 := measure_eq_zero_iff_ae_notMem.1 hzero
    filter_upwards [this] with ω hω using lt_of_le_of_ne (hY ω) (Ne.symm hω)
  refine ⟨hpos, ?_⟩
  -- the bound, by Fatou's lemma in the truncation level
  have hI : ∫⁻ ω, ‖Real.log (Y ω)‖ₑ ^ p ∂Q ≤ K := by
    have hlim : ∀ᵐ ω ∂Q, ‖Real.log (Y ω)‖ₑ ^ p =
        liminf (fun n : ℕ => ENNReal.ofReal (logCut n p (Y ω))) atTop := by
      filter_upwards [hpos] with ω hω
      refine (Tendsto.liminf_eq (f := atTop)
        ((tendsto_const_nhds (x := ‖Real.log (Y ω)‖ₑ ^ p)).congr' ?_)).symm
      filter_upwards [eventually_ge_atTop (Nat.ceil |Real.log (Y ω)|)] with n hn
      rw [logCut_of_le hω ((Nat.le_ceil _).trans (by exact_mod_cast hn)),
        Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [lintegral_congr_ae hlim]
    refine (lintegral_liminf_le' (u := atTop) (f := fun (n : ℕ) ω =>
      ENNReal.ofReal (logCut n p (Y ω))) fun n => hmc n).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hcut n (Nat.cast_nonneg n))
  have hm : AEStronglyMeasurable (fun ω => Real.log (Y ω)) Q :=
    (Real.measurable_log.comp_aemeasurable hmY).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le]
  calc _ ≤ K ^ (1 / p) := ENNReal.rpow_le_rpow hI (by positivity)
    _ = ENNReal.ofReal C := by rw [hK, one_div, ENNReal.rpow_rpow_inv hp0.ne']

end FatouLog

end KPZ.SHF.StationaryProof
