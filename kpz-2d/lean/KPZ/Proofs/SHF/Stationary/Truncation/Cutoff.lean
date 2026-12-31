module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Lemma 4.4 of the SHF paper: the cut-off functions `h_n`

Deterministic part of the proof of `KPZ.SHF.Truncation.Stmt` (`paper-shf/sections/04-stationary.tex:94`):
for a continuous `h ≥ 0` on a proper normed space and `N ≥ 0`, the function
`h_N = h · min(1, (N + 1 - |x|)⁺)` is continuous with compact support,
`h 1_{|x| ≤ N} ≤ h_N ≤ h 1_{|x| ≤ N + 1}`, `h_N` increases to `h`, and for a locally finite
measure `ζ`:

* `ζ(h_N) < ∞` and `∫ h_N dζ = ζ(h_N)` (`lintegral_truncCc_lt_top`, `integral_truncCc`);
* `ζ(h) ≤ ζ(h_N) + ζ(h 1_{|x| ≥ N})` (`lintegral_le_truncCc_add_tail`);
* `ζ(h_N) → ζ(h)` as `N → ∞` for every `ζ` (`tendsto_lintegral_truncCc`);
* the two events of the proof: `|ζ(h_N) - ζ(h)| ≥ δ` and `ζ(h_M) - ζ(h_N) > λ` imply that the tail
  `ζ(h 1_{|x| ≥ N})` exceeds `δ/2`, respectively `λ` (`lt_tail_of_le_abs_sub`,
  `lt_tail_of_lt_sub`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.TruncationCutoff

variable {V : Type*} [NormedAddCommGroup V]

/-- The cut-off weight `min(1, (N + 1 - |x|)⁺)`. -/
@[expose] public noncomputable def weight (N : ℝ) (x : V) : ℝ := max 0 (min 1 (N + 1 - ‖x‖))

public theorem weight_nonneg (N : ℝ) (x : V) : 0 ≤ weight N x := le_max_left _ _

public theorem weight_le_one (N : ℝ) (x : V) : weight N x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

public theorem weight_eq_one {N : ℝ} {x : V} (hx : ‖x‖ ≤ N) : weight N x = 1 := by
  unfold weight
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

public theorem weight_eq_zero {N : ℝ} {x : V} (hx : N + 1 ≤ ‖x‖) : weight N x = 0 := by
  unfold weight
  rw [max_eq_left (min_le_of_right_le (by linarith))]

public theorem weight_mono {N M : ℝ} (h : N ≤ M) (x : V) : weight N x ≤ weight M x :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

public theorem continuous_weight (N : ℝ) : Continuous (weight N : V → ℝ) := by
  unfold weight; fun_prop

variable [ProperSpace V]

/-- `h_N = h · weight N`, continuous with compact support. -/
@[expose] public noncomputable def truncCc (h : V → ℝ) (hh : Continuous h) (N : ℝ) : C_c(V, ℝ) where
  toFun x := h x * weight N x
  continuous_toFun := hh.mul (continuous_weight N)
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (N + 1)) fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp [weight_eq_zero hx.le]

public theorem truncCc_apply (h : V → ℝ) (hh : Continuous h) (N : ℝ) (x : V) :
    truncCc h hh N x = h x * weight N x := rfl

variable {h : V → ℝ} (hh : Continuous h)
include hh

public theorem truncCc_nonneg (h0 : ∀ x, 0 ≤ h x) (N : ℝ) (x : V) : 0 ≤ truncCc h hh N x :=
  mul_nonneg (h0 x) (weight_nonneg N x)

public theorem truncCc_le (h0 : ∀ x, 0 ≤ h x) (N : ℝ) (x : V) : truncCc h hh N x ≤ h x :=
  mul_le_of_le_one_right (h0 x) (weight_le_one N x)

public theorem truncCc_mono (h0 : ∀ x, 0 ≤ h x) {N M : ℝ} (hNM : N ≤ M) (x : V) :
    truncCc h hh N x ≤ truncCc h hh M x :=
  mul_le_mul_of_nonneg_left (weight_mono hNM x) (h0 x)

public theorem truncCc_eq {N : ℝ} {x : V} (hx : ‖x‖ ≤ N) : truncCc h hh N x = h x := by
  rw [truncCc_apply, weight_eq_one hx, mul_one]

variable [MeasurableSpace V] [BorelSpace V]

/-- `ζ(h_N) < ∞` for a locally finite `ζ`. -/
public theorem lintegral_truncCc_lt_top (ζ : Measure V) [IsLocallyFiniteMeasure ζ] (N : ℝ) :
    ∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ < ⊤ :=
  ((truncCc h hh N).continuous.integrable_of_hasCompactSupport
    (truncCc h hh N).hasCompactSupport).lintegral_lt_top

/-- `∫ h_N dζ = ζ(h_N)`. -/
public theorem integral_truncCc (h0 : ∀ x, 0 ≤ h x) (ζ : Measure V) (N : ℝ) :
    ∫ x, truncCc h hh N x ∂ζ = (∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (truncCc_nonneg hh h0 N))
    (truncCc h hh N).continuous.aestronglyMeasurable

omit [BorelSpace V] in
public theorem lintegral_truncCc_le (h0 : ∀ x, 0 ≤ h x) (ζ : Measure V) (N : ℝ) :
    ∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂ζ :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (truncCc_le hh h0 N x)

omit [BorelSpace V] in
public theorem lintegral_truncCc_mono (h0 : ∀ x, 0 ≤ h x) (ζ : Measure V) {N M : ℝ}
    (hNM : N ≤ M) :
    ∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ ≤ ∫⁻ x, ENNReal.ofReal (truncCc h hh M x) ∂ζ :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (truncCc_mono hh h0 hNM x)

/-- `ζ(h) ≤ ζ(h_N) + ζ(h 1_{|x| ≥ N})`. -/
public theorem lintegral_le_truncCc_add_tail (ζ : Measure V) (N : ℝ) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂ζ ≤ ∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ +
      ∫⁻ x in {x | N ≤ ‖x‖}, ENNReal.ofReal (h x) ∂ζ := by
  have hS : MeasurableSet {x : V | N ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  rw [← lintegral_indicator hS, ← lintegral_add_left (show Measurable fun x =>
    ENNReal.ofReal (truncCc h hh N x) from (truncCc h hh N).continuous.measurable.ennreal_ofReal)]
  refine lintegral_mono fun x => ?_
  by_cases hx : N ≤ ‖x‖
  · rw [Set.indicator_of_mem (show x ∈ {x : V | N ≤ ‖x‖} from hx)]
    exact le_add_self
  · rw [truncCc_eq hh (not_le.1 hx).le]
    exact le_self_add

/-- Monotone convergence: `ζ(h_N) → ζ(h)` for every measure `ζ`. -/
public theorem tendsto_lintegral_truncCc (h0 : ∀ x, 0 ≤ h x) (ζ : Measure V) :
    Tendsto (fun N : ℕ => ∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (h x) ∂ζ)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun N => (truncCc h hh N).continuous.measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x N M hNM => ENNReal.ofReal_le_ofReal
      (truncCc_mono hh h0 (Nat.cast_le.2 hNM) x)) (ae_of_all _ fun x => ?_)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖x‖
  refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
  rw [truncCc_eq hh (hN₀.trans (Nat.cast_le.2 hN))]

/-- If `|ζ(h_N) - ζ(h)| ≥ δ > 0` then the tail `ζ(h 1_{|x| ≥ N})` exceeds `δ / 2`. -/
public theorem lt_tail_of_le_abs_sub (h0 : ∀ x, 0 ≤ h x) (ζ : Measure V)
    [IsLocallyFiniteMeasure ζ] {N δ : ℝ} (hδ : 0 < δ)
    (hle : δ ≤ |(∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ).toReal -
      (∫⁻ x, ENNReal.ofReal (h x) ∂ζ).toReal|) :
    ENNReal.ofReal (δ / 2) < ∫⁻ x in {x | N ≤ ‖x‖}, ENNReal.ofReal (h x) ∂ζ := by
  set a := ∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ
  set b := ∫⁻ x, ENNReal.ofReal (h x) ∂ζ
  set t := ∫⁻ x in {x | N ≤ ‖x‖}, ENNReal.ofReal (h x) ∂ζ
  by_cases ht : t = ⊤
  · rw [ht]; exact ENNReal.ofReal_lt_top
  have ha : a ≠ ⊤ := (lintegral_truncCc_lt_top hh ζ N).ne
  have hab : a ≤ b := lintegral_truncCc_le hh h0 ζ N
  have hbat : b ≤ a + t := lintegral_le_truncCc_add_tail hh ζ N
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, ht⟩) hbat
  have h1 : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb hab
  have h2 : b.toReal ≤ a.toReal + t.toReal := by
    rw [← ENNReal.toReal_add ha ht]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ht⟩) hbat
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)] at hle
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ht]
  linarith

/-- If `ζ(h_M) - ζ(h_N) > λ ≥ 0` then the tail `ζ(h 1_{|x| ≥ N})` exceeds `λ`. -/
public theorem lt_tail_of_lt_sub (h0 : ∀ x, 0 ≤ h x) (ζ : Measure V)
    [IsLocallyFiniteMeasure ζ] {N M lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : lam < (∫⁻ x, ENNReal.ofReal (truncCc h hh M x) ∂ζ).toReal -
      (∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ).toReal) :
    ENNReal.ofReal lam < ∫⁻ x in {x | N ≤ ‖x‖}, ENNReal.ofReal (h x) ∂ζ := by
  set a := ∫⁻ x, ENNReal.ofReal (truncCc h hh N x) ∂ζ
  set c := ∫⁻ x, ENNReal.ofReal (truncCc h hh M x) ∂ζ
  set t := ∫⁻ x in {x | N ≤ ‖x‖}, ENNReal.ofReal (h x) ∂ζ
  by_cases ht : t = ⊤
  · rw [ht]; exact ENNReal.ofReal_lt_top
  have ha : a ≠ ⊤ := (lintegral_truncCc_lt_top hh ζ N).ne
  have hcat : c ≤ a + t :=
    (lintegral_truncCc_le hh h0 ζ M).trans (lintegral_le_truncCc_add_tail hh ζ N)
  have h2 : c.toReal ≤ a.toReal + t.toReal := by
    rw [← ENNReal.toReal_add ha ht]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ht⟩) hcat
  rw [ENNReal.ofReal_lt_iff_lt_toReal hlam ht]
  linarith

end KPZ.SHF.TruncationCutoff
