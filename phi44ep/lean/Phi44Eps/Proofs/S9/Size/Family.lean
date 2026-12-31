module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Families of heat kernels and their mixtures

`HeatFamily p` contains the properties of the heat kernels of `ℤ³` and of a torus that the proof of Lemma 9.9 (`paper/phi44eps.tex`, line 3042) uses: they are even convolution kernels of probabilities and form a semigroup.
The kernel `D_{r,R}` is a mixture `∫ p_t dκ(t)` with a finite measure `κ` on the times `t ≥ r²`. `mix κ p s` is the mixture `∫ p_{t-s} dκ(t)`: with `a = r²` it is `D_{r,R}` for `s = 0`, the kernel of `f` for `s = a/4` and the covariance
of `ζ'` for `s = a/2` (line 3050). `hasSum_conv_mix`: the convolution with `p_b` is a shift of the time.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

/-- A family of nonnegative real numbers whose sum in `[0,∞]` is finite. -/
theorem hasSum_of_tsum_ofReal {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {a : ℝ} (ha : 0 ≤ a) (h : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal a) :
    HasSum f a := by
  have hs : Summable f := (ENNReal.summable_toReal (h ▸ ENNReal.ofReal_ne_top)).congr fun i => ENNReal.toReal_ofReal (hf i)
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs, ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) ha] at h
  exact h ▸ hs.hasSum

theorem tsum_ofReal_of_hasSum {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {a : ℝ} (h : HasSum f a) : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]

/-- The heat kernels of a countable group: even probabilities that form a semigroup. -/
structure HeatFamily {X : Type} [AddCommGroup X] (p : ℝ → X → ℝ) : Prop where
  cont : ∀ x, Continuous fun t => p t x
  nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ p t x
  hasSum_one : ∀ t, 0 ≤ t → HasSum (p t) 1
  conv : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, HasSum (fun y => p s y * p t (x - y)) (p (s + t) x)
  even : ∀ t x, p t (-x) = p t x

/-- The mixture `∫ p_{t-s} dκ(t)`. -/
@[expose] noncomputable def mix {X : Type} (κ : Measure ℝ) (p : ℝ → X → ℝ) (s : ℝ) (x : X) : ℝ := ∫ t, p (t - s) x ∂κ

section Mix

variable {X : Type} [AddCommGroup X] {p : ℝ → X → ℝ}

theorem HeatFamily.le_one (hp : HeatFamily p) {t : ℝ} (ht : 0 ≤ t) (x : X) : p t x ≤ 1 := le_hasSum (hp.hasSum_one t ht) x fun y _ => hp.nonneg t ht y

theorem HeatFamily.tsum_conv (hp : HeatFamily p) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    ∑' y, ENNReal.ofReal (p s y) * ENNReal.ofReal (p t (x - y)) = ENNReal.ofReal (p (s + t) x) := by
  rw [← tsum_ofReal_of_hasSum (fun y => mul_nonneg (hp.nonneg s hs y) (hp.nonneg t ht _)) (hp.conv s t hs ht x)]
  exact tsum_congr fun y => (ENNReal.ofReal_mul (hp.nonneg s hs y)).symm

theorem HeatFamily.measurable (hp : HeatFamily p) (s : ℝ) (x : X) : Measurable fun t => p (t - s) x :=
  ((hp.cont x).comp (continuous_id.sub continuous_const)).measurable

theorem HeatFamily.sub_comm (hp : HeatFamily p) (t : ℝ) (x y : X) : p t (x - y) = p t (y - x) := by rw [← hp.even, neg_sub]

variable {κ : Measure ℝ} {a s : ℝ} (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) (hs : s ≤ a)
include hp hκ hs

theorem ae_nonneg_shift : ∀ᵐ t ∂κ, ∀ x, 0 ≤ p (t - s) x := hκ.mono fun t ht x => hp.nonneg _ (by linarith) x

theorem mix_nonneg (x : X) : 0 ≤ mix κ p s x := integral_nonneg_of_ae ((ae_nonneg_shift hp hκ hs).mono fun _ h => h x)

variable [IsFiniteMeasure κ]

theorem integrable_mix (x : X) : Integrable (fun t => p (t - s) x) κ :=
  Integrable.of_bound (hp.measurable s x).aestronglyMeasurable 1 (hκ.mono fun t ht => by
    rw [Real.norm_of_nonneg (hp.nonneg _ (by linarith) x)]
    exact hp.le_one (by linarith) x)

theorem ofReal_mix (x : X) : ENNReal.ofReal (mix κ p s x) = ∫⁻ t, ENNReal.ofReal (p (t - s) x) ∂κ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_mix hp hκ hs x) ((ae_nonneg_shift hp hκ hs).mono fun _ h => h x)

variable [Countable X]

theorem hasSum_mix : HasSum (mix κ p s) (κ.real Set.univ) := by
  refine hasSum_of_tsum_ofReal (mix_nonneg hp hκ hs) measureReal_nonneg ?_
  simp only [ofReal_mix hp hκ hs]
  rw [← lintegral_tsum fun x => (hp.measurable s x).ennreal_ofReal.aemeasurable, ofReal_measureReal, ← lintegral_one]
  refine lintegral_congr_ae (hκ.mono fun t ht => ?_)
  have h0 : 0 ≤ t - s := by linarith
  simp only
  rw [tsum_ofReal_of_hasSum (hp.nonneg _ h0) (hp.hasSum_one _ h0), ENNReal.ofReal_one]

/-- The convolution with `p_b` is a shift of the time. -/
theorem tsum_conv_mix {b : ℝ} (hb : 0 ≤ b) (x : X) : ∑' y, ENNReal.ofReal (p b y) * ENNReal.ofReal (mix κ p s (x - y)) = ENNReal.ofReal (mix κ p (s - b) x) := by
  rw [ofReal_mix hp hκ (by linarith)]
  simp only [ofReal_mix hp hκ hs]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_tsum fun y => ((hp.measurable s _).ennreal_ofReal.const_mul _).aemeasurable]
  refine lintegral_congr_ae (hκ.mono fun t ht => ?_)
  simp only
  rw [hp.tsum_conv hb (by linarith : 0 ≤ t - s), show b + (t - s) = t - (s - b) by ring]

theorem hasSum_conv_mix {b : ℝ} (hb : 0 ≤ b) (x : X) : HasSum (fun y => p b y * mix κ p s (x - y)) (mix κ p (s - b) x) := by
  have h0 (y : X) := hp.nonneg b hb y
  refine hasSum_of_tsum_ofReal (fun y => mul_nonneg (h0 y) (mix_nonneg hp hκ hs _)) (mix_nonneg hp hκ (by linarith) x) ?_
  rw [← tsum_conv_mix hp hκ hs hb x]
  exact tsum_congr fun y => ENNReal.ofReal_mul (h0 y)

/-- The same between two sites. -/
theorem hasSum_conv_mix' {b : ℝ} (hb : 0 ≤ b) (x y : X) : HasSum (fun z => p b (x - z) * mix κ p s (z - y)) (mix κ p (s - b) (x - y)) := by
  rw [← (Equiv.subLeft x).hasSum_iff]
  refine (hasSum_conv_mix hp hκ hs hb (x - y)).congr_fun fun z => ?_
  simp only [Function.comp_apply, Equiv.subLeft_apply]
  rw [sub_sub_cancel, sub_right_comm]

omit [Countable X] [IsFiniteMeasure κ] hκ hs in
theorem mix_even (x : X) : mix κ p s (-x) = mix κ p s x := by simp only [mix, hp.even]

end Mix

end Phi44Eps.Proofs.ObsSize
