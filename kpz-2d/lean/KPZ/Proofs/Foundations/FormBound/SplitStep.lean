module

public import KPZ.Defs.Semigroup
import KPZ.Proofs.Foundations.FormBound.Free
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The norm of two free half steps with a multiplier

Transposing the outer half step reverses the drift. Cauchy–Schwarz in the
joining point then uses the weighted half-step estimate for each drift.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.FormBound

/-- The nonnegative free heat density for the particle coordinates. -/
@[expose] public noncomputable def freeDensity {n : ℕ} (α : Fin n → Plane) (s : ℝ)
    (x y : Fin n → Plane) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (heatKernel s (y i - x i - s • α i))

/-- The free kernel acting on an extended nonnegative function. -/
@[expose] public noncomputable def freeAction {n : ℕ} (α : Fin n → Plane) (s : ℝ)
    (g : (Fin n → Plane) → ℝ≥0∞) (x : Fin n → Plane) : ℝ≥0∞ :=
  ∫⁻ y, freeDensity α s x y * g y

public theorem measurable_freeDensity {n : ℕ} (α : Fin n → Plane) (s : ℝ) :
    Measurable (Function.uncurry (freeDensity α s)) := by
  unfold Function.uncurry freeDensity heatKernel
  fun_prop

public theorem measurable_freeAction {n : ℕ} (α : Fin n → Plane) (s : ℝ)
    {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (freeAction α s g) :=
  ((measurable_freeDensity α s).mul (hg.comp measurable_snd)).lintegral_prod_right'

private theorem transpose_freeDensity {n : ℕ} (α : Fin n → Plane) (s : ℝ)
    (x y : Fin n → Plane) : freeDensity α s x y = freeDensity (-α) s y x := by
  unfold freeDensity
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : x i - y i - s • (-α) i = -(y i - x i - s • α i) := by
    rw [Pi.neg_apply, smul_neg]
    abel
  simp only [he, heatKernel, norm_neg]

private theorem transpose_action {n : ℕ} (α : Fin n → Plane) (s : ℝ)
    {f g : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, (freeAction α s f x) * g x = ∫⁻ y, f y * freeAction (-α) s g y := by
  calc
    _ = ∫⁻ x, ∫⁻ y, freeDensity α s x y * f y * g x := by
      refine lintegral_congr fun x => ?_
      exact (lintegral_mul_const _ (((measurable_freeDensity α s).comp
        measurable_prodMk_left).mul hf)).symm
    _ = ∫⁻ y, ∫⁻ x, f y * (freeDensity (-α) s y x * g x) := by
      rw [lintegral_lintegral_swap (μ := volume) (ν := volume)
        ((((measurable_freeDensity α s).mul (hf.comp measurable_snd)).mul
          (hg.comp measurable_fst)).aemeasurable)]
      exact lintegral_congr fun y => lintegral_congr fun x => by
        rw [transpose_freeDensity, mul_left_comm, mul_assoc]
    _ = _ := by
      refine lintegral_congr fun y => ?_
      exact lintegral_const_mul _ (((measurable_freeDensity (-α) s).comp
        measurable_prodMk_left).mul hg)

private theorem cauchy_sq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * (∫⁻ x, g x ^ 2 ∂μ) := by
  have hc : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have he (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    hf.aemeasurable hg.aemeasurable) 2
  have he' (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    rw [one_div]
    exact he a
  simpa only [Pi.mul_apply, ENNReal.rpow_two, mul_pow, he'] using h

/-- A bound on the weighted square of each half step gives a norm bound on the split step. -/
public theorem split_step_sq_le {n : ℕ} (α : Fin n → Plane) {s : ℝ} (hs : 0 < s)
    {w : (Fin n → Plane) → ℝ≥0∞} (hw : Measurable w)
    {M c : ℝ≥0∞} (hM : M ≠ ⊤) (hwM : ∀ x, w x ≤ M) (hc0 : c ≠ 0)
    (hhalf : ∀ β ∈ ({α, -α} : Set (Fin n → Plane)),
      ∀ f : (Fin n → Plane) → ℝ≥0∞, Measurable f →
      ∫⁻ x, w x * freeAction β s f x ^ 2 ≤ c * ∫⁻ x, f x ^ 2)
    {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, freeAction α s (fun z => w z * freeAction α s g z) x ^ 2 ≤
      c ^ 2 * ∫⁻ x, g x ^ 2 := by
  let f := freeAction α s g
  let h := freeAction α s (fun z => w z * f z)
  have hf : Measurable f := measurable_freeAction α s hg
  have hh : Measurable h := measurable_freeAction α s (hw.mul hf)
  by_cases hgfin : (∫⁻ x, g x ^ 2) = ⊤
  · rw [hgfin, ENNReal.mul_top (pow_ne_zero _ hc0)]
    exact le_top
  have hhfin : (∫⁻ x, h x ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := 2) hM) hgfin) ?_
    refine (free_sq_lintegral_le α hs (hw.mul hf)).trans ?_
    change (∫⁻ x, (w x * f x) ^ 2) ≤ _
    simp_rw [mul_pow]
    refine (lintegral_mono fun x => mul_le_mul' (pow_le_pow_left' (hwM x) 2) le_rfl).trans ?_
    rw [lintegral_const_mul _ (hf.pow_const 2)]
    exact mul_le_mul' le_rfl (free_sq_lintegral_le α hs hg)
  let a x := w x ^ (2⁻¹ : ℝ) * f x
  let b x := w x ^ (2⁻¹ : ℝ) * freeAction (-α) s h x
  have hw_sq (x : Fin n → Plane) : (w x ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) = w x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hab (x : Fin n → Plane) :
      a x * b x = (w x * f x) * freeAction (-α) s h x := by
    unfold a b
    rw [mul_mul_mul_comm, ← pow_two, hw_sq, mul_assoc]
  have hcs := cauchy_sq volume (f := a) (g := b) ((hw.pow_const (2⁻¹ : ℝ)).mul hf)
    ((hw.pow_const (2⁻¹ : ℝ)).mul (measurable_freeAction (-α) s hh))
  change (∫⁻ x, a x * b x) ^ 2 ≤ (∫⁻ x, a x ^ 2) * (∫⁻ x, b x ^ 2) at hcs
  have hpair : (∫⁻ x, a x * b x) = ∫⁻ x, h x ^ 2 := by
    calc
      _ = ∫⁻ x, (w x * f x) * freeAction (-α) s h x := lintegral_congr hab
      _ = ∫⁻ x, h x * h x := (transpose_action α s (hw.mul hf) hh).symm
      _ = _ := lintegral_congr fun x => (pow_two (h x)).symm
  rw [hpair] at hcs
  have hcs' : (∫⁻ x, h x ^ 2) ^ 2 ≤
      (c * ∫⁻ x, g x ^ 2) * (c * ∫⁻ x, h x ^ 2) := by
    refine hcs.trans ?_
    simp_rw [a, b, mul_pow, hw_sq]
    exact mul_le_mul' (hhalf α (by simp) g hg) (hhalf (-α) (by simp) h hh)
  change (∫⁻ x, h x ^ 2) ≤ _
  by_cases hz : (∫⁻ x, h x ^ 2) = 0
  · simp [hz]
  let B := ∫⁻ x, h x ^ 2
  let D := c ^ 2 * ∫⁻ x, g x ^ 2
  change B ≤ D
  have hb : B ^ 2 ≤ D * B := by
    refine hcs'.trans_eq ?_
    dsimp only [D, B]
    rw [pow_two c]
    ac_rfl
  have hcancel := mul_le_mul' hb (le_refl B⁻¹)
  rwa [pow_two B, mul_assoc B B, mul_assoc D B, ENNReal.mul_inv_cancel hz hhfin,
    mul_one, mul_one] at hcancel

end KPZ.Foundations.FormBound
