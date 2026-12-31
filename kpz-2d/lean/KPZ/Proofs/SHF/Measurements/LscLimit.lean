module

public import KPZ.Defs.Measurements
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.GaussianSum
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.Lattice
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The normalisation of the point variance in the limit

Source: `paper-shf/sections/05-coupling.tex:93` (Step 3 of the proof of Proposition 5.3,
`p.meas`: "the normalisation `K_1(0)` of `𝒱` tends to `∫_0^1 dr/(4π(1+r)) = log 2/(4π)`").

`K_1(0) = ∫_0^1 ∫ ρ_d(z) p^{(l)}_{2(1+r)}(-z) dz dr` (`linearSmoothedCovariance η d l 1 0`, `ρ_d`
the rescaled autocorrelation of the mollifier, of mass `1` and supported in `|z| ≤ d/4`,
`p^{(l)}` the periodised heat kernel). For `|z| ≤ 1` and `2 ≤ s ≤ 4`:
`p_s(0) - |z|² ≤ p^{(l)}_s(z) ≤ p_s(0) + 8 Σ_{β ≠ 0} p_8(β)`, and the lattice sum is at most
`2/l` (`resolvent_periodize_heat_zero_le`). So `|K_1(0) - log 2/(4π)| ≤ d² + 16/l` (`lsc_near`),
and `K_1(0) → log 2/(4π)` as `d → 0`, `l → ∞` (`lsc_tendsto`).
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

/-- `p_s(z - x) ≤ 8 p_8(z)` for `|x| ≤ 1` and `2 ≤ s ≤ 4`. -/
theorem heat_shift_le {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 4) {x : Plane} (hx : ‖x‖ ≤ 1)
    (z : Plane) : heatKernel s (z - x) ≤ 8 * heatKernel 8 z := by
  unfold heatKernel
  set a := ‖z - x‖
  set c := ‖z‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hc : c ≤ a + ‖x‖ := by
    have := norm_add_le (z - x) x
    rwa [sub_add_cancel] at this
  have hc2 : c ^ 2 ≤ 2 * a ^ 2 + 2 := by
    have h1 : c ^ 2 ≤ (a + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    nlinarith [sq_nonneg (a - ‖x‖)]
  have hsa : a ^ 2 / 8 ≤ a ^ 2 / (2 * s) :=
    div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)
  have hexp : -a ^ 2 / (2 * s) ≤ 1 / 4 + -c ^ 2 / (2 * 8) := by
    rw [neg_div, neg_div]
    linarith
  have h14 : Real.exp (1 / 4) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 4 : ℝ))
    have h2 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 4)).le]
  have hpi := Real.pi_pos
  have hinv : (2 * Real.pi * s)⁻¹ ≤ (4 * Real.pi)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith)
  calc (2 * Real.pi * s)⁻¹ * Real.exp (-a ^ 2 / (2 * s))
      ≤ (4 * Real.pi)⁻¹ * Real.exp (1 / 4 + -c ^ 2 / (2 * 8)) :=
        mul_le_mul hinv (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
    _ = (4 * Real.pi)⁻¹ * (Real.exp (1 / 4) * Real.exp (-c ^ 2 / (2 * 8))) := by
        rw [Real.exp_add]
    _ ≤ (4 * Real.pi)⁻¹ * (2 * Real.exp (-c ^ 2 / (2 * 8))) := by
        gcongr
    _ = 8 * ((2 * Real.pi * 8)⁻¹ * Real.exp (-c ^ 2 / (2 * 8))) := by
        field_simp
        ring

/-- `p_s(0) - |x|² ≤ p_s(x)` for `s ≥ 1`. -/
theorem heat_zero_sub_le {s : ℝ} (hs : 1 ≤ s) (x : Plane) :
    heatKernel s 0 - ‖x‖ ^ 2 ≤ heatKernel s x := by
  unfold heatKernel
  rw [norm_zero]
  have hpi := Real.pi_pos
  have hs0 : 0 < s := by linarith
  set u := ‖x‖ ^ 2 / (2 * s)
  have hu : 0 ≤ u := by positivity
  have he : 1 - u ≤ Real.exp (-‖x‖ ^ 2 / (2 * s)) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-u)]
  have hinv : (2 * Real.pi * s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])
  have hu' : u ≤ ‖x‖ ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hpos : 0 ≤ (2 * Real.pi * s)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left he hpos, mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hinv)]

/-- The periodised heat kernel near the origin: `p_s(0) - |x|² ≤ p^{(l)}_s(x) ≤ p_s(0) + 16/l`
for `|x| ≤ 1`, `s = 2s'`, `1 ≤ s' ≤ 2`, `l ≥ 4`. -/
theorem periodize_heat_near {l : ℝ≥0∞} (hl : 4 ≤ l) (hlt : l < ⊤) {s : ℝ} (hs : 1 ≤ s)
    (hs' : s ≤ 2) {x : Plane} (hx : ‖x‖ ≤ 1) :
    heatKernel (2 * s) 0 - ‖x‖ ^ 2 ≤ periodize l (heatKernel (2 * s)) x ∧
      periodize l (heatKernel (2 * s)) x ≤ heatKernel (2 * s) 0 + 16 / l.toReal := by
  classical
  have hs0 : 0 < s := by linarith
  have hl4 : (4 : ℝ) ≤ l.toReal := by
    have := ENNReal.toReal_mono hlt.ne hl
    simpa using this
  have hl0 : l.toReal ≠ 0 := by linarith
  have hS := (resolvent_shifted_heat_bounds hl hs0 x).1
  have hn (β : lattice l) : 0 ≤ heatKernel (2 * s) (x - β) :=
    resolvent_heatKernel_nonneg (by linarith) _
  let β₀ : lattice l := ⟨0, WeightAux.zero_mem_lattice l⟩
  refine ⟨?_, ?_⟩
  · refine (heat_zero_sub_le (by linarith) x).trans ?_
    have h := hS.le_tsum β₀ fun i _ => hn i
    change heatKernel (2 * s) (x - 0) ≤ _ at h
    rwa [sub_zero] at h
  · have hS8 := (resolvent_shifted_heat_bounds hl (s := 4) (by norm_num) 0).1
    set c := heatKernel (2 * s) 0 - 8 * heatKernel (2 * 4) 0
    have hterm (β : lattice l) : heatKernel (2 * s) (x - β) ≤
        8 * heatKernel (2 * 4) (0 - β) + if β = β₀ then c else 0 := by
      by_cases hβ : β = β₀
      · subst hβ
        simp only [↓reduceIte, c]
        change heatKernel (2 * s) (x - 0) ≤ 8 * heatKernel (2 * 4) (0 - 0) +
          (heatKernel (2 * s) 0 - 8 * heatKernel (2 * 4) 0)
        rw [sub_zero, sub_zero]
        have := resolvent_heatKernel_radial_le (s := 2 * s) (by linarith)
          (show ‖(0 : Plane)‖ ≤ ‖x‖ by rw [norm_zero]; exact norm_nonneg x)
        linarith
      · simp only [hβ, ↓reduceIte, add_zero]
        have h := heat_shift_le (s := 2 * s) (by linarith) (by linarith)
          (show ‖-x‖ ≤ 1 by rwa [norm_neg]) (-(β : Plane))
        rw [neg_sub_neg] at h
        rw [zero_sub]
        norm_num at h ⊢
        exact h
    have hsum2 : Summable fun β : lattice l => if β = β₀ then c else 0 :=
      (hasSum_ite_eq β₀ c).summable
    have hle := hS.tsum_le_tsum hterm ((hS8.mul_left 8).add hsum2)
    rw [Summable.tsum_add (hS8.mul_left 8) hsum2, tsum_mul_left, tsum_ite_eq] at hle
    have hz := resolvent_periodize_heat_zero_le hl0 (s := 4) (by norm_num)
    have hp8 : heatKernel (2 * 4) 0 = 1 / (4 * Real.pi * 4) := by
      unfold heatKernel
      rw [norm_zero]
      norm_num
      ring
    have hsq : 1 ≤ Real.sqrt (Real.pi * 4) := by
      rw [Real.one_le_sqrt]
      nlinarith [Real.two_le_pi]
    have h1 : 1 / (l.toReal * Real.sqrt (Real.pi * 4)) ≤ 1 / l.toReal :=
      one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by linarith) hsq)
    have h2 : 1 / l.toReal ^ 2 ≤ 1 / l.toReal :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    change periodize l (heatKernel (2 * s)) x ≤ _ at hle
    unfold periodize at hz
    have h16 : 16 / l.toReal = 8 * (1 / l.toReal + 1 / l.toReal) := by ring
    rw [h16]
    simp only [c] at hle
    have hz' : ∑' β : lattice l, heatKernel (2 * 4) (0 - (β : Plane)) ≤
        1 / (4 * Real.pi * 4) + 1 / (l.toReal * Real.sqrt (Real.pi * 4)) + 1 / l.toReal ^ 2 := hz
    set T := ∑' β : lattice l, heatKernel (2 * 4) (0 - (β : Plane))
    calc periodize l (heatKernel (2 * s)) x
        ≤ 8 * T + (heatKernel (2 * s) 0 - 8 * heatKernel (2 * 4) 0) := hle
      _ ≤ 8 * (1 / (4 * Real.pi * 4) + 1 / (l.toReal * Real.sqrt (Real.pi * 4)) +
          1 / l.toReal ^ 2) + (heatKernel (2 * s) 0 - 8 * heatKernel (2 * 4) 0) := by gcongr
      _ = heatKernel (2 * s) 0 + 8 * (1 / (l.toReal * Real.sqrt (Real.pi * 4)) +
          1 / l.toReal ^ 2) := by rw [hp8]; ring
      _ ≤ heatKernel (2 * s) 0 + 8 * (1 / l.toReal + 1 / l.toReal) := by gcongr

/-- **`|K_1(0) - log 2/(4π)| ≤ d² + 16/l`** for `0 < d ≤ 1`, `4 ≤ l < ∞`. -/
theorem lsc_near (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {l : ℝ≥0∞} (hl : 4 ≤ l)
    (hlt : l < ⊤) :
    |linearSmoothedCovariance η d l 1 0 - Real.log 2 / (4 * Real.pi)| ≤
      d ^ 2 + 16 / l.toReal := by
  let ρ := rescale d η.autocorr
  have hρn : ∀ x, 0 ≤ ρ x := resolvent_rescale_autocorr_nonneg η
  have hρc : Continuous ρ := resolvent_continuous_rescale_autocorr η d
  have hρv (x : Plane) (hx : d / 4 < ‖x‖) : ρ x = 0 := resolvent_rescale_autocorr_vanishes η hd hx
  have hρi : Integrable ρ :=
    hρc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro' (isCompact_closedBall 0 (d / 4)) Metric.isClosed_closedBall
        (fun x hx => hρv x (by
          simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)))
  have hρm : (∫ x, ρ x) = 1 := by
    have he := ofReal_integral_eq_lintegral_ofReal hρi (ae_of_all _ hρn)
    rw [resolvent_lintegral_rescale_autocorr η hd, ← ENNReal.ofReal_one] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hρn) zero_le_one).mp he
  let K := fun (r : ℝ) (x : Plane) => periodize l (heatKernel (2 * (1 + r))) (-x)
  have hKm : Measurable (Function.uncurry K) := by
    let : Countable (lattice l) := KPZ.countable_lattice l
    unfold K periodize
    apply Measurable.tsum
    intro β
    exact resolvent_measurable_heatKernel.comp
      ((measurable_const.mul (measurable_const.add measurable_fst)).prodMk
        (measurable_snd.neg.sub_const (β : Plane)))
  let F := fun r => ∫ x, ρ x * K r x
  have hFm : Measurable F :=
    (((hρc.measurable.comp measurable_snd).mul hKm).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  let p := fun r : ℝ => heatKernel (2 * (1 + r)) 0
  have hp (r : ℝ) : p r = (4 * Real.pi)⁻¹ * (1 + r)⁻¹ := by
    simp only [p, heatKernel, norm_zero]
    rw [show ((0 : ℝ) ^ 2) = 0 by norm_num, neg_zero, zero_div, Real.exp_zero, mul_one,
      show 2 * Real.pi * (2 * (1 + r)) = (4 * Real.pi) * (1 + r) by ring, mul_inv]
  set E := 16 / l.toReal
  have hl4 : (4 : ℝ) ≤ l.toReal := by
    have := ENNReal.toReal_mono hlt.ne hl
    simpa using this
  have hE : 0 ≤ E := by positivity
  have hF (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : p r - d ^ 2 ≤ F r ∧ F r ≤ p r + E := by
    have hK (x : Plane) (hx : ‖x‖ ≤ d / 4) := periodize_heat_near hl hlt
      (show 1 ≤ 1 + r by linarith [hr.1]) (show 1 + r ≤ 2 by linarith [hr.2])
      (x := -x) (by rw [norm_neg]; linarith)
    have hKn (x : Plane) : 0 ≤ K r x := by
      show 0 ≤ periodize l (heatKernel (2 * (1 + r))) (-x)
      unfold periodize
      exact tsum_nonneg fun β => resolvent_heatKernel_nonneg (by linarith [hr.1]) _
    have hlow (x : Plane) : ρ x * (p r - d ^ 2) ≤ ρ x * K r x := by
      by_cases hx : ‖x‖ ≤ d / 4
      · refine mul_le_mul_of_nonneg_left ?_ (hρn x)
        have h1 := (hK x hx).1
        rw [norm_neg] at h1
        have : ‖x‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        change heatKernel (2 * (1 + r)) 0 - d ^ 2 ≤ periodize l (heatKernel (2 * (1 + r))) (-x)
        linarith
      · rw [hρv x (lt_of_not_ge hx), zero_mul, zero_mul]
    have hu (x : Plane) : ρ x * K r x ≤ ρ x * (p r + E) := by
      by_cases hx : ‖x‖ ≤ d / 4
      · exact mul_le_mul_of_nonneg_left (hK x hx).2 (hρn x)
      · rw [hρv x (lt_of_not_ge hx), zero_mul, zero_mul]
    have hi : Integrable (fun x => ρ x * K r x) := by
      refine (hρi.mul_const (p r + E)).mono
        ((hρc.measurable.mul (hKm.of_uncurry_left (x := r))).aestronglyMeasurable) ?_
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hρn x) (hKn x)), Real.norm_eq_abs]
      exact (hu x).trans (le_abs_self _)
    have hlo := integral_mono (hρi.mul_const _) hi hlow
    have hhi := integral_mono hi (hρi.mul_const _) hu
    rw [integral_mul_const, hρm, one_mul] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hLdef : linearSmoothedCovariance η d l 1 0 = ∫ r in (0 : ℝ)..1, F r := by
    simp only [linearSmoothedCovariance, F, K, ρ, zero_sub]
  have hpc : IntervalIntegrable p volume 0 1 := by
    rw [funext hp]
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.inv₀ ?_)
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    change (1 : ℝ) + r ≠ 0
    exact ne_of_gt (by linarith [hr.1])
  have hpint : ∫ r in (0 : ℝ)..1, p r = Real.log 2 / (4 * Real.pi) := by
    rw [funext hp, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun x => x⁻¹) (1 : ℝ),
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
    ring
  have hFi : IntervalIntegrable F volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const ((4 * Real.pi)⁻¹ + E + 1)).mono hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h := hF r ⟨hr.1.le, hr.2⟩
    have hp0 : 0 ≤ p r := by rw [hp]; have := hr.1; positivity
    have hp1 : p r ≤ (4 * Real.pi)⁻¹ := by
      rw [hp]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith [hr.1]))
    have hd2 : d ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hlow := intervalIntegral.integral_mono_on zero_le_one (hpc.sub intervalIntegrable_const)
    hFi (fun r hr => (hF r hr).1)
  have hhigh := intervalIntegral.integral_mono_on zero_le_one hFi
    (hpc.add intervalIntegrable_const) (fun r hr => (hF r hr).2)
  rw [intervalIntegral.integral_sub hpc intervalIntegrable_const, intervalIntegral.integral_const,
    hpint] at hlow
  rw [intervalIntegral.integral_add hpc intervalIntegrable_const, intervalIntegral.integral_const,
    hpint] at hhigh
  simp only [sub_zero, one_smul] at hlow hhigh
  rw [hLdef, abs_sub_le_iff]
  constructor <;> linarith [sq_nonneg d]

/-- **Step 3: `K_1(0) → log 2/(4π)`** as `d → 0` and `l → ∞`. -/
theorem lsc_tendsto (η : Mollifier) {d : ℕ → ℝ} {l : ℕ → ℝ≥0∞} (hd : ∀ k, 0 < d k)
    (hd0 : Tendsto d atTop (𝓝 0)) (hl : Tendsto (fun k => (l k).toReal) atTop atTop)
    (hlt : ∀ k, l k < ⊤) :
    Tendsto (fun k => linearSmoothedCovariance η (d k) (l k) 1 0) atTop
      (𝓝 (Real.log 2 / (4 * Real.pi))) := by
  have hb : Tendsto (fun k => d k ^ 2 + 16 / (l k).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => d k ^ 2) atTop (𝓝 0) := by simpa using hd0.pow 2
    have h2 : Tendsto (fun k => 16 / (l k).toReal) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hl).const_mul 16
    simpa using h1.add h2
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb)
  filter_upwards [hd0.eventually (eventually_le_nhds one_pos), hl.eventually_ge_atTop 4]
    with k hk1 hk4
  have hl4 : (4 : ℝ≥0∞) ≤ l k := by
    have := (ENNReal.ofReal_le_iff_le_toReal (hlt k).ne).2 hk4
    simpa using this
  rw [Real.norm_eq_abs]
  exact lsc_near η (hd k) hk1 hl4 (hlt k)

end KPZ.SHF.MeasurementsProof
