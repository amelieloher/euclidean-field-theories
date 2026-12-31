module

public import Phi44Eps.Defs.P1a.Scaling
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of finite measures with bounded moments

Paper `paper/phi44eps.tex`, line 3536: the moments of the measures are bounded, so every subsequence has a further one along which they converge against continuous functions of polynomial growth.
The families are indexed by an arbitrary filter, and ultrafilters take the place of subsequences. A family with bounded moments whose limits along any two finer ultrafilters are equal converges (`exists_limit_measure`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Phi44Eps.Proofs.FixedUnique

variable {E κ : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- All moments are bounded along the filter. -/
@[expose] def HasMoments (l : Filter κ) (μ : κ → Measure E) : Prop := ∀ p : ℕ, ∃ C : ℝ, ∀ᶠ j in l, ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) ∂μ j ≤ ENNReal.ofReal C

omit [BorelSpace E] in
theorem HasMoments.mono {l l' : Filter κ} {μ : κ → Measure E} (h : HasMoments l μ) (hl : l' ≤ l) : HasMoments l' μ :=
  fun p => (h p).imp fun _ hC => hC.filter_mono hl

omit [BorelSpace E] in
theorem HasMoments.eventually_finite {l : Filter κ} {μ : κ → Measure E} (h : HasMoments l μ) : ∀ᶠ j in l, IsFiniteMeasure (μ j) := by
  obtain ⟨C, hC⟩ := h 0
  filter_upwards [hC] with j hj
  refine ⟨?_⟩
  simp only [pow_zero, ENNReal.ofReal_one, lintegral_one] at hj
  exact hj.trans_lt ENNReal.ofReal_lt_top

theorem toFinite_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} (h : IsFiniteMeasure μ) : (toFinite μ : Measure X) = μ := by
  have e : toFinite μ = ⟨μ, h⟩ := dite_eq_left h
  rw [e]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_weight (p : ℕ) : Continuous fun z : E => (1 + ‖z‖) ^ p := by fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
private theorem one_le_weight (z : E) : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)

/-- A function of polynomial growth is integrable if the moments are finite. -/
theorem integrable_of_moment {μ : Measure E} {p : ℕ} {A : ℝ} (h : ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) ∂μ < ⊤) {F : E → ℝ} (hF : Continuous F) (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p) :
    Integrable F μ := by
  have h1 : Integrable (fun z : E => (1 + ‖z‖) ^ p) μ :=
    ⟨(continuous_weight p).measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => pow_nonneg (zero_le_one.trans (one_le_weight z)) p)).2 h⟩
  exact (h1.const_mul A).mono' hF.measurable.aestronglyMeasurable (ae_of_all _ hA)

/-- `F` cut off at the height `K`. -/
private noncomputable def clip (K t : ℝ) : ℝ := max (-K) (min K t)

private theorem abs_clip_le {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : |clip K t| ≤ K := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_sub_clip_le {K : ℝ} (hK : 0 < K) (t : ℝ) : |t - clip K t| ≤ t ^ 2 / K := by
  rw [le_div_iff₀ hK]
  unfold clip
  rcases le_total K t with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  rw [min_eq_right h]
  rcases le_total (-K) t with h' | h'
  · rw [max_eq_right h', sub_self, abs_zero, zero_mul]
    positivity
  · rw [max_eq_left h', abs_of_nonpos (by linarith)]
    nlinarith

/-- The error of the cutoff, from the moment of order `2p`. -/
private theorem abs_integral_clip_le {μ : Measure E} [IsFiniteMeasure μ] {p : ℕ} {A C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K)
    (h : ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ (2 * p)) ∂μ ≤ ENNReal.ofReal C) {F : E → ℝ} (hF : Continuous F) (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p) :
    |∫ z, F z ∂μ - ∫ z, clip K (F z) ∂μ| ≤ A ^ 2 * C / K := by
  have hw0 (z : E) : 0 ≤ (1 + ‖z‖) ^ (2 * p) := pow_nonneg (zero_le_one.trans (one_le_weight z)) _
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa using this
  have hwi : Integrable (fun z : E => (1 + ‖z‖) ^ (2 * p)) μ :=
    ⟨(continuous_weight _).measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hw0)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hwC : ∫ z, (1 + ‖z‖) ^ (2 * p) ∂μ ≤ C := by
    rwa [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hw0), ENNReal.ofReal_le_ofReal_iff hC] at h
  have hFi : Integrable F μ := (hwi.const_mul A).mono' hF.measurable.aestronglyMeasurable (ae_of_all _ fun z =>
    (hA z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_weight z) (by omega)) hA0))
  have hc : Continuous fun z => clip K (F z) := by unfold clip; fun_prop
  have hci : Integrable (fun z => clip K (F z)) μ := (integrable_const K).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun z => abs_clip_le hK.le _)
  rw [← integral_sub hFi hci]
  calc |∫ z, (F z - clip K (F z)) ∂μ| ≤ ∫ z, |F z - clip K (F z)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, A ^ 2 / K * (1 + ‖z‖) ^ (2 * p) ∂μ := by
        refine integral_mono (hFi.sub hci).abs (hwi.const_mul _) fun z => (abs_sub_clip_le hK _).trans ?_
        rw [div_mul_eq_mul_div, ← sq_abs, pow_mul', ← mul_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hA z) 2) hK.le
    _ = A ^ 2 / K * ∫ z, (1 + ‖z‖) ^ (2 * p) ∂μ := integral_const_mul _ _
    _ ≤ A ^ 2 / K * C := mul_le_mul_of_nonneg_left hwC (by positivity)
    _ = _ := by ring

/-- The moments of a weak limit are finite. -/
private theorem moment_limit {l : Filter κ} [l.NeBot] {μ : κ → FiniteMeasure E} {ν : FiniteMeasure E} (hw : Tendsto μ l (𝓝 ν)) {p : ℕ} {C : ℝ}
    (hC : ∀ᶠ j in l, ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) ∂(μ j : Measure E) ≤ ENNReal.ofReal C) : ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) ∂(ν : Measure E) ≤ ENNReal.ofReal C := by
  let G (n : ℕ) : E →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound ⟨fun z => min ((1 + ‖z‖) ^ p).toNNReal n, by fun_prop⟩ n fun x y => by
    rw [NNReal.dist_eq, abs_le]
    have h1 : ((min ((1 + ‖x‖) ^ p).toNNReal n : ℝ≥0) : ℝ) ≤ n := by exact_mod_cast min_le_right _ _
    have h2 : ((min ((1 + ‖y‖) ^ p).toNNReal n : ℝ≥0) : ℝ) ≤ n := by exact_mod_cast min_le_right _ _
    constructor <;> simp only [ContinuousMap.coe_mk] <;> linarith [NNReal.coe_nonneg (min ((1 + ‖x‖) ^ p).toNNReal n), NNReal.coe_nonneg (min ((1 + ‖y‖) ^ p).toNNReal n)]
  have h1 (n : ℕ) : ∫⁻ z, G n z ∂(ν : Measure E) ≤ ENNReal.ofReal C := by
    refine le_of_tendsto (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hw (G n)) (hC.mono fun j hj => (lintegral_mono fun z => ?_).trans hj)
    exact ENNReal.coe_le_coe.2 (min_le_left _ _)
  have h3 : Tendsto (fun n : ℕ => ∫⁻ z, G n z ∂(ν : Measure E)) atTop (𝓝 (∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) ∂(ν : Measure E))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ((G n).continuous.measurable.coe_nnreal_ennreal).aemeasurable) (ae_of_all _ fun z m n hmn => ?_) (ae_of_all _ fun z => ?_)
    · exact ENNReal.coe_le_coe.2 (min_le_min_left _ (Nat.cast_le.2 hmn))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈((1 + ‖z‖) ^ p).toNNReal⌉₊] with n hn
      exact congrArg ENNReal.ofNNReal (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))).symm
  exact le_of_tendsto' h3 h1

/-- **Weak convergence with bounded moments** gives the convergence against continuous functions of polynomial growth. -/
theorem HasMoments.tendsto_integral {l : Filter κ} [l.NeBot] {μ : κ → Measure E} (h : HasMoments l μ) {ν : FiniteMeasure E} (hw : Tendsto (fun j => toFinite (μ j)) l (𝓝 ν)) {F : E → ℝ}
    (hF : Continuous F) {A : ℝ} {p : ℕ} (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p) :
    Integrable F (ν : Measure E) ∧ (∀ᶠ j in l, Integrable F (μ j)) ∧ Tendsto (fun j => ∫ z, F z ∂μ j) l (𝓝 (∫ z, F z ∂(ν : Measure E))) := by
  have hfin := h.eventually_finite
  have hν (p : ℕ) : ∃ C : ℝ, ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) ∂(ν : Measure E) ≤ ENNReal.ofReal C := by
    obtain ⟨C, hC⟩ := h p
    refine ⟨C, moment_limit hw ?_⟩
    filter_upwards [hC, hfin] with j h1 h2
    rwa [toFinite_eq h2]
  obtain ⟨C₀, hC₀⟩ := h p
  obtain ⟨D₀, hD₀⟩ := hν p
  refine ⟨integrable_of_moment (hD₀.trans_lt ENNReal.ofReal_lt_top) hF hA, hC₀.mono fun j hj => integrable_of_moment (hj.trans_lt ENNReal.ofReal_lt_top) hF hA, ?_⟩
  obtain ⟨C, hC⟩ := h (2 * p)
  obtain ⟨D, hD⟩ := hν (2 * p)
  rw [Metric.tendsto_nhds]
  intro e he
  set M : ℝ := max 1 (max C D) with hM
  have hM0 : 0 < M := one_pos.trans_le (le_max_left _ _)
  set K : ℝ := 3 * (A ^ 2 * M + 1) / e with hKdef
  have hK : 0 < K := by positivity
  have hMK : A ^ 2 * M / K < e / 3 := by
    rw [hKdef, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let G : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => clip K (F x)) (by unfold clip; fun_prop) K fun x => abs_clip_le hK.le _
  have hG := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hw) G
  filter_upwards [hC, hfin, (Metric.tendsto_nhds.1 hG) (e / 3) (by positivity)] with j hj hjf hGj
  rw [toFinite_eq hjf] at hGj
  have h1 := abs_integral_clip_le hM0.le hK (hj.trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right 1 _)))) hF hA
  have h2 := abs_integral_clip_le hM0.le hK (hD.trans (ENNReal.ofReal_le_ofReal ((le_max_right C _).trans (le_max_right 1 _)))) hF hA
  have h3 : |∫ x, clip K (F x) ∂μ j - ∫ x, clip K (F x) ∂(ν : Measure E)| < e / 3 := hGj
  rw [Real.dist_eq]
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Compactness**: measures with bounded moments converge along every ultrafilter. -/
theorem HasMoments.exists_ultra [ProperSpace E] {U : Ultrafilter κ} {μ : κ → Measure E} (h : HasMoments (U : Filter κ) μ) : ∃ ν : FiniteMeasure E, Tendsto (fun j => toFinite (μ j)) U (𝓝 ν) := by
  obtain ⟨C, hC⟩ := h 1
  have hu : Tendsto (fun n : ℕ => C.toNNReal / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (C.toNNReal : ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun n => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  have hcomp := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (E := E) C.toNNReal hu (fun n : ℕ => isCompact_closedBall (0 : E) n) (Or.inl inferInstance)
  have hmem : ∀ᶠ j in (U : Filter κ), toFinite (μ j) ∈ {ρ : FiniteMeasure E | ρ.mass ≤ C.toNNReal ∧ ∀ n : ℕ, ρ (Metric.closedBall (0 : E) n)ᶜ ≤ C.toNNReal / ((n : ℝ≥0) + 1)} := by
    filter_upwards [hC, h.eventually_finite] with j hj hf
    have hm : Measurable fun z : E => ENNReal.ofReal ((1 + ‖z‖) ^ 1) := (continuous_weight 1).measurable.ennreal_ofReal
    have hj' : ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ 1) ∂μ j ≤ C.toNNReal := hj
    refine ⟨?_, fun n => ?_⟩
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, toFinite_eq hf]
      refine le_trans ?_ hj'
      rw [← lintegral_one]
      exact lintegral_mono fun z => by
        rw [pow_one]
        exact ENNReal.one_le_ofReal.2 (one_le_weight z)
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, toFinite_eq hf, ENNReal.coe_div (by positivity), ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
      refine le_trans ?_ hj'
      refine le_trans ?_ (mul_meas_ge_le_lintegral hm (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞))
      refine mul_le_mul_right (measure_mono fun z hz => ?_) _
      have hz' : (n : ℝ) < ‖z‖ := by simpa using hz
      change ((((n : ℝ≥0) + 1 : ℝ≥0)) : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ‖z‖) ^ 1)
      rw [pow_one, ENNReal.ofReal, ENNReal.coe_le_coe]
      refine NNReal.le_toNNReal_of_coe_le ?_
      push_cast
      linarith
  obtain ⟨ν, -, hν⟩ := hcomp.ultrafilter_le_nhds' (U.map fun j => toFinite (μ j)) hmem
  exact ⟨ν, hν⟩

/-- **Convergence from uniqueness of the limits.** -/
theorem HasMoments.exists_limit_measure [ProperSpace E] {l : Filter κ} [l.NeBot] {μ : κ → Measure E} (h : HasMoments l μ)
    (huniq : ∀ (U U' : Ultrafilter κ) (ν ν' : FiniteMeasure E), ↑U ≤ l → ↑U' ≤ l → Tendsto (fun j => toFinite (μ j)) U (𝓝 ν) → Tendsto (fun j => toFinite (μ j)) U' (𝓝 ν') → ν = ν') :
    ∃ ν : FiniteMeasure E, Tendsto (fun j => toFinite (μ j)) l (𝓝 ν) := by
  obtain ⟨ν, hν⟩ := (h.mono (Ultrafilter.of_le l)).exists_ultra
  refine ⟨ν, (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_⟩
  obtain ⟨ν', hν'⟩ := (h.mono hU).exists_ultra
  rwa [huniq _ U ν ν' (Ultrafilter.of_le l) hU hν hν']

end Phi44Eps.Proofs.FixedUnique
