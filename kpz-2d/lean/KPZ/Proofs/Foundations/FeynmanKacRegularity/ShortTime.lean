module

public import KPZ.Proofs.Foundations.FeynmanKacRegularity.Splitting
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The potential contribution at a short terminal bridge

When both endpoints approach `y`, the action per unit time tends to `V y`
in the fixed bridge representation. Boundedness allows the limit through
the bridge expectation.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.FeynmanKacRegularity

variable {n : ℕ}

public theorem tendsto_joining {s : ℝ} (hs : 0 < s) (x y g : Config n) :
    Tendsto (fun h => joining s h x y g) (𝓝[>] 0) (𝓝 y) := by
  have hc : ContinuousAt (fun h => joining s h x y g) 0 := by
    unfold joining
    have h₁ : ContinuousAt (fun h => s / (s + h)) 0 :=
      continuousAt_const.div (continuous_const.add continuous_id).continuousAt (by simpa using hs.ne')
    have h₂ : ContinuousAt (fun h => s * h / (s + h)) 0 :=
      (continuous_const.mul continuous_id).continuousAt.div
        (continuous_const.add continuous_id).continuousAt (by simpa using hs.ne')
    exact (continuousAt_const.add (h₁.smul continuousAt_const)).add
      ((Real.continuous_sqrt.continuousAt.comp h₂).smul continuousAt_const)
  have he : joining s 0 x y g = y := by
    rw [joining_eq s 0 (by simpa using hs.ne') x y g]
    simp
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  change Tendsto _ _ (𝓝 (joining s 0 x y g)) at hl
  rwa [he] at hl

private theorem timeLaw_real_univ : timeLaw.real univ = 1 := by
  simp [Measure.real, Real.volume_Ioc]

private theorem average_potential_tendsto {V : Config n → ℝ} (hV : Continuous V)
    {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) {z : ℝ → Config n} {y : Config n}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 y)) (b : Bridges n) :
    Tendsto (fun h => ∫ θ, V (position h (z h) y b θ) ∂timeLaw) (𝓝[>] 0) (𝓝 (V y)) := by
  have hi : (∫ _ : ℝ, V y ∂timeLaw) = V y := by
    rw [integral_const, timeLaw_real_univ, one_smul]
  rw [← hi]
  have hc := hV.comp (continuous_position n)
  apply tendsto_integral_filter_of_norm_le_const
  · refine Eventually.of_forall fun h => ?_
    have he : Continuous (fun θ => V (position h (z h) y b θ)) :=
      hc.comp ((continuous_const (y := (((h, z h, y) : FeynmanKac.Params n), b))).prodMk continuous_id)
    exact he.aestronglyMeasurable
  · exact ⟨M, Eventually.of_forall fun h => ae_of_all _ fun θ => hM _⟩
  · refine ae_of_all _ fun θ => ?_
    have he : position 0 y y b θ = y := by simp [position]
    have hq' : Tendsto (fun h => ((((h, z h, y) : FeynmanKac.Params n), b), θ))
        (𝓝[>] 0) (𝓝 ((((0, y, y) : FeynmanKac.Params n), b), θ)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
        (hz.prodMk_nhds tendsto_const_nhds)).prodMk_nhds tendsto_const_nhds
        |>.prodMk_nhds tendsto_const_nhds
    have H := hc.continuousAt.tendsto.comp hq'
    change Tendsto (fun h => V (position h (z h) y b θ)) _ (𝓝 (V (position 0 y y b θ))) at H
    rwa [he] at H

private theorem small_action_eventually {V : Config n → ℝ} {M : ℝ}
    (hM : ∀ z, ‖V z‖ ≤ M) (z : ℝ → Config n) (y : Config n) :
    ∀ᶠ h in 𝓝[>] 0, 0 < h ∧ ∀ b, ‖action V h (z h) y b‖ ≤ 1 := by
  have hc : ContinuousAt (fun h : ℝ => h * M) 0 :=
    (continuous_id.mul continuous_const).continuousAt
  have he : ∀ᶠ h in 𝓝 (0 : ℝ), h * M < 1 :=
    hc.eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with h hh h'
  refine ⟨hh, fun b => (norm_action_le hM h (z h) y b).trans ?_⟩
  exact (by simpa only [abs_of_pos hh] using h'.le)

private theorem exp_action_quotient {V : Config n → ℝ} {M : ℝ}
    (hM : ∀ z, ‖V z‖ ≤ M) {h : ℝ} (hh : 0 < h) (z y : Config n)
    (b : Bridges n) (hsmall : ‖action V h z y b‖ ≤ 1) :
    ‖(Real.exp (action V h z y b) - 1) / h‖ ≤ 2 * M := by
  rw [norm_div, Real.norm_eq_abs h, abs_of_pos hh, div_le_iff₀ hh]
  calc
    _ ≤ 2 * ‖action V h z y b‖ := Real.abs_exp_sub_one_le hsmall
    _ ≤ 2 * M * h := by
      have h := norm_action_le hM h z y b
      rw [abs_of_pos hh] at h
      linarith only [h]

private theorem exp_action_quotient_tendsto {V : Config n → ℝ} (hV : Continuous V)
    {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) {z : ℝ → Config n} {y : Config n}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 y)) (b : Bridges n) :
    Tendsto (fun h => (Real.exp (action V h (z h) y b) - 1) / h) (𝓝[>] 0) (𝓝 (V y)) := by
  let J (h : ℝ) := ∫ θ, V (position h (z h) y b θ) ∂timeLaw
  let A (h : ℝ) := action V h (z h) y b
  have hd : Tendsto (fun h => (Real.exp (A h) - 1 - A h) / h) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun h : ℝ => h * M ^ 2)
    · filter_upwards [small_action_eventually hM z y] with h ⟨hh, hb⟩
      rw [norm_div, Real.norm_eq_abs h, abs_of_pos hh, div_le_iff₀ hh]
      have hA := norm_action_le hM h (z h) y b
      rw [abs_of_pos hh] at hA
      calc
        _ ≤ ‖A h‖ ^ 2 := Real.norm_exp_sub_one_sub_id_le (hb b)
        _ ≤ (h * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
        _ = _ := by ring
    · have h : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_mul] using h.mul (tendsto_const_nhds (x := M ^ 2))
  have hl := hd.add (average_potential_tendsto hV hM hz b)
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
  change _ / h + J h = _
  have he : A h = h * J h := rfl
  change (Real.exp (A h) - 1 - A h) / h + J h = (Real.exp (A h) - 1) / h
  have hh₀ : h ≠ 0 := ne_of_gt hh
  field_simp
  rw [he]
  ring

public theorem ratio_short_time {V : Config n → ℝ} (hV : Continuous V)
    {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) {z : ℝ → Config n} {y : Config n}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun h => (ratio V h (z h) y - 1) / h) (𝓝[>] 0) (𝓝 (V y)) := by
  let F (h : ℝ) (b : Bridges n) := (Real.exp (action V h (z h) y b) - 1) / h
  have hC (h : ℝ) : Continuous (fun b => Real.exp (action V h (z h) y b)) :=
    Real.continuous_exp.comp ((continuous_action hV hM).comp
      ((continuous_const (y := ((h, z h, y) : FeynmanKac.Params n))).prodMk continuous_id))
  have he (h : ℝ) : (∫ b, F h b ∂bridgeLaw n) = (ratio V h (z h) y - 1) / h := by
    have hi : Integrable (fun b => Real.exp (action V h (z h) y b)) (bridgeLaw n) := by
      refine Integrable.of_bound (hC h).aestronglyMeasurable (Real.exp (|h| * M)) (ae_of_all _ fun b => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (le_abs_self _).trans (norm_action_le hM _ _ _ _)
    simp only [F, integral_div, integral_sub hi (integrable_const _), integral_const,
      probReal_univ, one_smul, ratio]
  simp_rw [← he]
  have hl : Tendsto (fun h => ∫ b, F h b ∂bridgeLaw n) (𝓝[>] 0)
      (𝓝 (∫ _ : Bridges n, V y ∂bridgeLaw n)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun h =>
        (((hC h).sub continuous_const).div_const h).aestronglyMeasurable
    · refine ⟨2 * M, ?_⟩
      filter_upwards [small_action_eventually hM z y] with h ⟨hh, hb⟩
      exact ae_of_all _ fun b => exp_action_quotient hM hh (z h) y b (hb b)
    · exact ae_of_all _ fun b => exp_action_quotient_tendsto hV hM hz b
  simpa only [integral_const, probReal_univ, one_smul] using hl

public theorem ratio_short_time_bound {V : Config n → ℝ} (hV : Continuous V)
    {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) (z y : Config n) {h : ℝ} (hh : 0 < h) (hs : h * M ≤ 1) :
    ‖(ratio V h z y - 1) / h‖ ≤ 2 * M := by
  have hb (b : Bridges n) : ‖action V h z y b‖ ≤ 1 :=
    (norm_action_le hM h z y b).trans (by simpa only [abs_of_pos hh] using hs)
  have hc : Continuous (fun b => Real.exp (action V h z y b)) :=
    Real.continuous_exp.comp ((continuous_action hV hM).comp
      ((continuous_const (y := ((h, z, y) : FeynmanKac.Params n))).prodMk continuous_id))
  have hi : Integrable (fun b => Real.exp (action V h z y b)) (bridgeLaw n) := by
    refine Integrable.of_bound hc.aestronglyMeasurable (Real.exp 1) (ae_of_all _ fun b => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans (hb b)
  have h1 : (∫ _ : Bridges n, (1 : ℝ) ∂bridgeLaw n) = 1 := by simp
  rw [ratio, ← h1, ← integral_sub hi (integrable_const _), ← integral_div]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := bridgeLaw n) (ae_of_all _ fun b =>
      exp_action_quotient hM hh z y b (hb b)))

end KPZ.Foundations.FeynmanKacRegularity
