module

public import KPZ.Proofs.Sec06.Expansion.FreeTransferL1
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Free Gaussian marginal and time integration bounds used in the comparison
of trial tests before schedule saturation, Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Foundations

public theorem freeTransfer_finite_measurable_bound {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {r t : ℝ} (hr : 0 < r)
    {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Measurable f) {U : ℝ} (hU : ∀ X, |f X| ≤ U) :
    Measurable (freeTransfer l r t f) ∧ ∀ X, |freeTransfer l r t f X| ≤ U := by
  let _ := Trial.transferKernel_markov (zero_lt_one.trans_le hl) hlt n
  let g (Z : Fin n → Plane) := ((r,t),Z)
  have hg : Measurable g := measurable_const.prodMk measurable_id
  have he : freeTransfer l r t f = fun Z => ∫ X, f X ∂Trial.transferKernel l n (g Z) :=
    funext fun Z => (Trial.transferKernel_integral hr f hf Z).symm
  rw [he]
  refine ⟨(hf.stronglyMeasurable.integral_kernel (κ := Trial.transferKernel l n)).measurable.comp hg,
    fun Z => ?_⟩
  have hh := norm_integral_le_of_norm_le_const
      (μ := Trial.transferKernel l n (g Z)) (f := f)
      (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hU X))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh

private theorem abs_integrable_of_bound {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun x => |f x|) μ :=
  (Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hM x))).abs

/-- Two finite-period backward rows can be compared under the same lifted Gaussian
reference by estimating both against the planar row. -/
public theorem freeTransfer_two_periods_L1 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {l L : ℝ≥0∞}, 1 ≤ l → l < ⊤ → 1 ≤ L → L < ⊤ →
      ∀ {r t : ℝ}, 0 < r → r ≤ t → t ≤ 2 → Real.sqrt t ≤ min l.toReal L.toReal →
      ∀ {n : ℕ} {f g : (Fin n → Plane) → ℝ}, Measurable f → Measurable g →
      IsPeriodicTest l f → IsPeriodicTest L g → ∀ U : ℝ, 0 < U →
      (∀ X, |f X| ≤ U) → (∀ X, |g X| ≤ U) →
      (∫ Z, |freeTransfer l r t f Z - freeTransfer L r t g Z| ∂freeTupleLaw n t) ≤
        (∫ X, |f X - g X| ∂freeTupleLaw n r) +
          C * n * U * Real.exp (-c * (min l.toReal L.toReal)^2) := by
  obtain ⟨c,C,hc,hC,h⟩ := freeTransfer_L1_comparison
  refine ⟨c/2,2*C,by positivity,by positivity,?_⟩
  intro l L hl hlt hL hLt r t hr hrt ht₂ hscale n f g hf hg hp hq U hU hbf hbg
  let Q := freeTupleLaw n t
  let _ : IsProbabilityMeasure Q := freeTupleLaw_probability (hr.trans_le hrt) _
  let f₁ (x : Fin n → Plane) := freeTransfer l r t f x
  let f₂ (x : Fin n → Plane) := freeTransfer ⊤ r t g x
  let f₃ (x : Fin n → Plane) := freeTransfer L r t g x
  obtain ⟨hm₁,hb₁⟩ := freeTransfer_finite_measurable_bound hl hlt hr hf hbf
  obtain ⟨hm₃,hb₃⟩ := freeTransfer_finite_measurable_bound hL hLt hr hg hbg
  have hm₂ : Measurable f₂ ∧ ∀ X, |f₂ X| ≤ U := by
    let g' (X : Fin n → Plane) := U⁻¹ * g X
    have hg' : Measurable g' := hg.const_mul _
    have hb' (X) : |g' X| ≤ 1 := by
      dsimp only [g']
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hU.le), ← div_eq_inv_mul, div_le_one₀ hU]
      exact hbg X
    have hp' : IsPeriodicTest ⊤ g' := by
      intro β hβ X
      have hh : β = 0 := funext fun i => by
        change β i = 0
        simpa only [lattice_top, Set.mem_singleton_iff] using hβ i
      rw [hh, add_zero]
    have h' := (freePositionTransfer ⊤ le_top n r r t hr le_rfl hrt g' hg' hp' hb')
    have he (X : Fin n → Plane) : g X = U * g' X := by
      dsimp only [g']
      rw [← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]
    have hmul : freeTransfer ⊤ r t g = fun Z => U * freeTransfer ⊤ r t g' Z := by
      conv_lhs => rw [funext he]
      funext Z
      by_cases hrt' : r < t
      · rw [freeTransfer, freeTransfer, ite_eq_left hrt', ite_eq_left hrt', ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun X => by ring)
      · rw [freeTransfer, freeTransfer, ite_eq_right hrt', ite_eq_right hrt']
    change Measurable (freeTransfer ⊤ r t g) ∧ _
    refine ⟨hmul ▸ h'.2.1.const_mul U,fun X => ?_⟩
    change |freeTransfer ⊤ r t g X| ≤ U
    rw [hmul, abs_mul, abs_of_nonneg hU.le]
    exact mul_le_of_le_one_right hU.le (h'.1 X)
  have hab (p q : (Fin n → Plane) → ℝ) (hp : Measurable p) (hq : Measurable q)
      (hbp : ∀ Z, |p Z| ≤ U) (hbq : ∀ Z, |q Z| ≤ U) :
      Integrable (fun Z => |p Z - q Z|) Q :=
    abs_integrable_of_bound (hp.sub hq)
      (fun Z => (abs_sub _ _).trans (add_le_add (hbp Z) (hbq Z)))
  have he₁ := h hl hlt hr hrt (hscale.trans (min_le_left _ _)) hf hg hp U hU hbf hbg
  have he₂ := h hL hLt hr hrt (hscale.trans (min_le_right _ _)) hg hg hq U hU hbg hbg
  have hzero : (∫ X, |g X-g X| ∂freeTupleLaw n r) = 0 := by simp
  rw [hzero, zero_add] at he₂
  let m := min l.toReal L.toReal
  have hsq (z : ℝ) (hz : m ≤ z) :
      Real.exp (-c * z ^ 2 / t) ≤ Real.exp (-(c/2) * m ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (hr.trans_le hrt)]
    have hm : 0 ≤ m := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hh := pow_le_pow_left₀ hm hz 2
    have hh' := mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ c / 2 * m ^ 2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hh hc.le, hh']
  calc
    _ ≤ (∫ X, |f₁ X - f₂ X| ∂Q) + ∫ X, |f₃ X - f₂ X| ∂Q := by
      rw [← integral_add (hab f₁ f₂ hm₁ hm₂.1 hb₁ hm₂.2)
        (hab f₃ f₂ hm₃ hm₂.1 hb₃ hm₂.2)]
      exact integral_mono (hab f₁ f₃ hm₁ hm₃ hb₁ hb₃)
        ((hab f₁ f₂ hm₁ hm₂.1 hb₁ hm₂.2).add (hab f₃ f₂ hm₃ hm₂.1 hb₃ hm₂.2))
        (fun Z => abs_sub_le _ _ _ |>.trans_eq (by rw [abs_sub_comm (f₂ Z)]))
    _ ≤ ((∫ X, |f X-g X| ∂freeTupleLaw n r) + C*n*U*Real.exp (-(c/2)*m^2)) +
        C*n*U*Real.exp (-(c/2)*m^2) := by
      exact add_le_add (he₁.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hsq _ (min_le_left _ _)) (by positivity)) _))
        (he₂.trans (mul_le_mul_of_nonneg_left (hsq _ (min_le_right _ _)) (by positivity)))
    _ = _ := by ring

/-- A uniform Gaussian (L^1) difference between the integrands bounds the
difference between their time integrals. -/
public theorem timeIntegral_L1_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {T B D : ℝ} (hT : 0 ≤ T)
    {F G : ℝ × E → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hB : ∀ r ∈ Ioc 0 T, ∀ X, |F (r,X)| ≤ B ∧ |G (r,X)| ≤ B)
    (hD : ∀ r ∈ Ioc 0 T, (∫ X, |F (r,X)-G (r,X)| ∂μ) ≤ D) :
    (∫ X, |(∫ r in (0 : ℝ)..T, F (r,X)) - ∫ r in (0 : ℝ)..T, G (r,X)| ∂μ) ≤ T * D := by
  let timeMeasure : Measure ℝ := volume.restrict (Ioc 0 T)
  let _ : IsFiniteMeasure timeMeasure := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)))
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))
  have hFI : Integrable F (timeMeasure.prod μ) := Integrable.of_bound hF.aestronglyMeasurable B
    ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure) (ν := μ)).ae hmem |>.mono fun z hz => by
      rw [Real.norm_eq_abs]
      exact (hB z.1 hz z.2).1)
  have hGI : Integrable G (timeMeasure.prod μ) := Integrable.of_bound hG.aestronglyMeasurable B
    ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure) (ν := μ)).ae hmem |>.mono fun z hz => by
      rw [Real.norm_eq_abs]
      exact (hB z.1 hz z.2).2)
  simp_rw [intervalIntegral.integral_of_le hT]
  change (∫ X, |(∫ r, F (r,X) ∂timeMeasure) - ∫ r, G (r,X) ∂timeMeasure| ∂μ) ≤ _
  calc
    _ ≤ ∫ X, ∫ r, |F (r,X) - G (r,X)| ∂timeMeasure ∂μ := by
      apply integral_mono_ae (hFI.integral_prod_right.sub hGI.integral_prod_right).abs
        ((hFI.sub hGI).abs.integral_prod_right)
      filter_upwards [hFI.prod_left_ae, hGI.prod_left_ae] with X hf hg
      simp only [Pi.sub_apply]
      rw [← integral_sub hf hg, ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := timeMeasure) (fun r => F (r,X) - G (r,X))
    _ = ∫ r, ∫ X, |F (r,X) - G (r,X)| ∂μ ∂timeMeasure := (integral_integral_swap (hFI.sub hGI).abs).symm
    _ ≤ ∫ _ : ℝ, D ∂timeMeasure := integral_mono_ae ((hFI.sub hGI).abs.integral_prod_left)
      (integrable_const _) (hmem.mono fun r hr => hD r hr)
    _ = _ := by
      rw [integral_const, measureReal_def, show timeMeasure univ = ENNReal.ofReal T by
        rw [show timeMeasure = volume.restrict (Ioc 0 T) from rfl, Measure.restrict_apply MeasurableSet.univ,
          univ_inter, Real.volume_Ioc, sub_zero], ENNReal.toReal_ofReal hT, smul_eq_mul]

end KPZ.Expansion
