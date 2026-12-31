module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Bounds in `L^r` of nonnegative real functions

Support for `TiltProjectedCoupling` (P2:L5626-5659): the norm bounds of the atoms of the
error expansion and their closure under sums, weighted averages, products and powers.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {r r' a b A B c : ℝ} {f g : Z → ℝ}

/-- `f` is a measurable nonnegative function whose `L^r` norm is at most `B`. -/
structure Lpb (μ : Measure Z) (r : ℝ) (f : Z → ℝ) (B : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ z, 0 ≤ f z
  le : eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal B

theorem Lpb.mono (h : Lpb μ r g B) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (hle : ∀ᵐ z ∂μ, f z ≤ g z) : Lpb μ r f B := by
  refine ⟨hf, h0, (eLpNorm_mono_ae_real hf.aestronglyMeasurable ?_).trans h.le⟩
  filter_upwards [hle] with z hz
  rwa [Real.norm_of_nonneg (h0 z)]

theorem Lpb.weaken (h : Lpb μ r f A) (hAB : A ≤ B) : Lpb μ r f B :=
  ⟨h.meas, h.nonneg, h.le.trans (ENNReal.ofReal_le_ofReal hAB)⟩

theorem Lpb.add (hr : 1 ≤ r) (hf : Lpb μ r f A) (hg : Lpb μ r g B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Lpb μ r (fun z => f z + g z) (A + B) := by
  refine ⟨hf.meas.add hg.meas, fun z => add_nonneg (hf.nonneg z) (hg.nonneg z), ?_⟩
  rw [ENNReal.ofReal_add hA hB]
  refine (eLpNorm_add_le ?_).trans (add_le_add hf.le hg.le)
  exact ENNReal.one_le_ofReal.2 hr

theorem Lpb.zero : Lpb μ r (fun _ => (0 : ℝ)) 0 := by
  refine ⟨measurable_const, fun _ => le_rfl, ?_⟩
  change eLpNorm (0 : Z → ℝ) _ _ ≤ _
  rw [eLpNorm_zero]
  exact zero_le

theorem Lpb.sum {ι : Type*} {s : Finset ι} {F : ι → Z → ℝ} {M : ι → ℝ} (hr : 1 ≤ r)
    (h : ∀ i ∈ s, Lpb μ r (F i) (M i)) (hM : ∀ i ∈ s, 0 ≤ M i) :
    Lpb μ r (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using Lpb.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Lpb.add hr (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        (fun j hj => hM j (Finset.mem_insert_of_mem hj)))
      (hM i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg fun j hj => hM j (Finset.mem_insert_of_mem hj))

theorem Lpb.const_mul (hc : 0 ≤ c) (hf : Lpb μ r f B) :
    Lpb μ r (fun z => c * f z) (c * B) := by
  refine ⟨hf.meas.const_mul c, fun z => mul_nonneg hc (hf.nonneg z), ?_⟩
  have h : (fun z => c * f z) = c • f := rfl
  rw [h, eLpNorm_const_smul, Real.enorm_of_nonneg hc, ENNReal.ofReal_mul hc]
  gcongr
  exact hf.le

/-- A weighted average keeps a common bound. -/
theorem Lpb.average {ι : Type*} [Fintype ι] {w : ι → ℝ} {F : ι → Z → ℝ} (hr : 1 ≤ r)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (h : ∀ i, Lpb μ r (F i) B) (hB : 0 ≤ B) :
    Lpb μ r (fun z => ∑ i, w i * F i z) B := by
  have := Lpb.sum (s := Finset.univ) (M := fun i => w i * B) hr
    (fun i _ => (h i).const_mul (hw i)) (fun i _ => mul_nonneg (hw i) hB)
  rwa [← Finset.sum_mul, h1, one_mul] at this

theorem Lpb.exponent [IsProbabilityMeasure μ] (hrr : r ≤ r') (hf : Lpb μ r' f B) :
    Lpb μ r f B :=
  ⟨hf.meas, hf.nonneg,
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hrr)).trans hf.le⟩

/-- Hölder's inequality. -/
theorem Lpb.mul (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (h : a⁻¹ + b⁻¹ = r⁻¹)
    (hf : Lpb μ a f A) (hg : Lpb μ b g B) (hA : 0 ≤ A) :
    Lpb μ r (fun z => f z * g z) (A * B) := by
  refine ⟨hf.meas.mul hg.meas, fun z => mul_nonneg (hf.nonneg z) (hg.nonneg z), ?_⟩
  have : ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal r) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
      ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_add (inv_nonneg.2 ha.le)
      (inv_nonneg.2 hb.le), h]
  have e : (fun z => f z * g z) = f • g := rfl
  rw [e, ENNReal.ofReal_mul hA]
  exact (eLpNorm_smul_le_mul_eLpNorm hf.meas.aestronglyMeasurable
    hg.meas.aestronglyMeasurable).trans (mul_le_mul' hf.le hg.le)

theorem Lpb.pow {n : ℕ} (hn : 0 < n) (hf : Lpb μ (r * n) f A) (hA : 0 ≤ A) :
    Lpb μ r (fun z => f z ^ n) (A ^ n) := by
  refine ⟨hf.meas.pow_const n, fun z => pow_nonneg (hf.nonneg z) n, ?_⟩
  have e : (fun z => f z ^ n) = fun z => ‖f z‖ ^ (n : ℝ) := by
    funext z
    rw [Real.norm_of_nonneg (hf.nonneg z), Real.rpow_natCast]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [e, eLpNorm_norm_rpow f hf.meas.aestronglyMeasurable hn',
    ← ENNReal.ofReal_mul' hn'.le, ENNReal.ofReal_pow hA, ← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow hf.le hn'.le

/-- The `r`-th moment of a bound. -/
theorem lintegral_rpow_eq_eLpNorm (hr : 0 < r) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) :
    (∫⁻ z, ENNReal.ofReal (f z) ^ r ∂μ) = eLpNorm f (ENNReal.ofReal r) μ ^ r := by
  have h1 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h1 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
    ENNReal.rpow_one]
  refine lintegral_congr fun z => ?_
  rw [Real.enorm_of_nonneg (h0 z)]

theorem Lpb.lintegral_le (hr : 0 < r) (hf : Lpb μ r f B) :
    (∫⁻ z, ENNReal.ofReal (f z) ^ r ∂μ) ≤ ENNReal.ofReal B ^ r := by
  rw [lintegral_rpow_eq_eLpNorm hr hf.meas hf.nonneg]
  exact ENNReal.rpow_le_rpow hf.le hr.le

theorem Lpb.of_lintegral (hr : 0 < r) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (h : (∫⁻ z, ENNReal.ofReal (f z) ^ r ∂μ) ≤ ENNReal.ofReal B ^ r) : Lpb μ r f B := by
  rw [lintegral_rpow_eq_eLpNorm hr hf h0] at h
  exact ⟨hf, h0, (ENNReal.rpow_le_rpow_iff hr).1 h⟩

theorem Lpb.indicator {E : Set Z} (hE : MeasurableSet E) (hr : 0 < r) (hB : 0 ≤ B)
    (h : μ E ≤ ENNReal.ofReal (B ^ r)) : Lpb μ r (E.indicator fun _ => (1 : ℝ)) B := by
  refine ⟨measurable_const.indicator hE, fun z => Set.indicator_nonneg (by simp) z, ?_⟩
  have h1 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  rw [eLpNorm_indicator_const hE.nullMeasurableSet h1 ENNReal.ofReal_ne_top,
    enorm_one, one_mul, ENNReal.toReal_ofReal hr.le]
  calc μ E ^ (1 / r) ≤ (ENNReal.ofReal B ^ r) ^ (1 / r) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hB hr.le]
        exact ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal B := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

end SigmaModel.TiltProjectedCoupling
