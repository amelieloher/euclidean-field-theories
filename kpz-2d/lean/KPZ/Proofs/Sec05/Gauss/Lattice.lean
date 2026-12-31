module

public import KPZ.Statements.Sec05.Gauss
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import KPZ.Proofs.Common.Lattice

/-!
Separated translates and Gaussian lattice sums used in Lemma 5.5.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace KPZ

/-- Two distinct translates are at least one period apart. -/
public theorem gauss_lattice_separated {l : ℝ≥0∞} (h : 2 ≤ l.toReal)
    {β γ : lattice l} (hne : β ≠ γ) : l.toReal ≤ ‖(β : Plane) - γ‖ := by
  obtain ⟨k, hk⟩ := β.property
  obtain ⟨m, hm⟩ := γ.property
  have hkm : k ≠ m := by
    intro he
    exact hne (Subtype.ext (hk.symm.trans (he ▸ hm)))
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ m i := by
    by_contra hn
    push Not at hn
    exact hkm (funext hn)
  have hc : ((β : Plane) - γ) i = l.toReal * ((k i : ℝ) - (m i : ℝ)) := by
    rw [PiLp.sub_apply, ← hk, ← hm]
    change l.toReal * (k i : ℝ) - l.toReal * (m i : ℝ) = _
    ring
  have hδ : (1 : ℝ) ≤ |(k i : ℝ) - (m i : ℝ)| := by
    have H : (1 : ℤ) ≤ |k i - m i| := by
      exact Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hi))
    exact_mod_cast H
  calc
    l.toReal = l.toReal * 1 := by rw [mul_one]
    _ ≤ |((β : Plane) - γ) i| := by
      rw [hc, abs_mul, abs_of_nonneg (by linarith : 0 ≤ l.toReal)]
      exact mul_le_mul_of_nonneg_left hδ (by linarith)
    _ ≤ _ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ((β : Plane) - (γ : Plane)) i

/-- Dilation of the lattice by a positive factor. -/
@[expose] public noncomputable def gaussLatticeDilation (l : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    lattice l ≃ lattice (ENNReal.ofReal a * l) where
  toFun β := ⟨a • β.1, by
    obtain ⟨k, hk⟩ := β.property
    refine ⟨k, ?_⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ← hk, smul_smul]⟩
  invFun β := ⟨a⁻¹ • β.1, by
    obtain ⟨k, hk⟩ := β.property
    refine ⟨k, ?_⟩
    rw [← hk, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
      smul_smul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]⟩
  left_inv β := Subtype.ext (by simp only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul])
  right_inv β := Subtype.ext (by simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul])

/-- Scale change for a periodized potential, with the factor from planar volume. -/
public theorem gauss_periodize_pairPotential_scale (η : Mollifier) {r : ℝ} (hr : 0 < r)
    (l : ℝ≥0∞) (d v : ℝ) (x : Plane) :
    periodize (l / ENNReal.ofReal r) (pairPotential η (d / r) v) (r⁻¹ • x) =
      r ^ 2 * periodize l (pairPotential η d v) x := by
  have hf (w : Plane) : pairPotential η (d / r) v (r⁻¹ • w) =
      r ^ 2 * pairPotential η d v w := by
    unfold pairPotential rescale
    rw [smul_smul, show (d / r)⁻¹ * r⁻¹ = d⁻¹ by field_simp, div_pow, inv_div]
    ring
  have hl : ENNReal.ofReal r⁻¹ * l = l / ENNReal.ofReal r := by
    rw [ENNReal.ofReal_inv_of_pos hr, div_eq_mul_inv, mul_comm]
  unfold periodize
  rw [← hl, ← (gaussLatticeDilation l (inv_pos.mpr hr)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun β => ?_
  change pairPotential η (d / r) v (r⁻¹ • x - r⁻¹ • (β : Plane)) = _
  rw [← smul_sub, hf]

private theorem gauss_heatKernel_double (s : ℝ) (x : Plane) :
    4 * heatKernel (4 * s) ((2 : ℝ) • x) = heatKernel s x := by
  unfold heatKernel
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have he : -((2 : ℝ) * ‖x‖) ^ 2 / (2 * (4 * s)) = -‖x‖ ^ 2 / (2 * s) := by
    rw [show -((2 : ℝ) * ‖x‖) ^ 2 = 4 * (-‖x‖ ^ 2) by ring,
      show 2 * (4 * s) = 4 * (2 * s) by ring, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [he, ← mul_assoc]
  congr 1
  by_cases hs : s = 0
  · simp [hs]
  field_simp

/-- Summability and uniform-in-position boundedness of the periodized Gaussian
for any fixed positive variance and periods at least two. -/
public theorem gauss_periodized_heat_bound {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ≥0∞, 2 ≤ l → ∀ x : Plane,
      Summable (fun β : lattice l => heatKernel s (x - β)) ∧
        periodize l (heatKernel s) x ≤ C := by
  refine ⟨4 * (1 / (4 * Real.pi * (2 * s)) + 1 / Real.sqrt (Real.pi * (2 * s)) + 1),
    by positivity, ?_⟩
  intro l hl x
  let e := gaussLatticeDilation l (by norm_num : (0 : ℝ) < 2)
  have hp : (4 : ℝ≥0∞) ≤ ENNReal.ofReal 2 * l := by
    norm_num
    calc
      _ = (2 : ℝ≥0∞) * 2 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨hS, hB⟩ := resolvent_shifted_heat_bounds hp (by positivity : 0 < 2 * s) ((2 : ℝ) • x)
  rw [show 2 * (2 * s) = 4 * s by ring] at hS hB
  have he (β : lattice l) :
      heatKernel s (x - β) = 4 * heatKernel (4 * s) ((2 : ℝ) • x - (e β : Plane)) := by
    change _ = 4 * heatKernel (4 * s) ((2 : ℝ) • x - (2 : ℝ) • (β : Plane))
    rw [← smul_sub, gauss_heatKernel_double]
  have hsum : Summable (fun β : lattice l => heatKernel s (x - β)) := by
    simp_rw [he]
    exact (e.summable_iff.mpr hS).mul_left 4
  refine ⟨hsum, ?_⟩
  unfold periodize
  simp_rw [he]
  rw [tsum_mul_left, e.tsum_eq (fun β => heatKernel (4 * s) ((2 : ℝ) • x - β))]
  exact mul_le_mul_of_nonneg_left hB (by norm_num)

/-- Unfolding the periodization under the planar heat measure. -/
public theorem gauss_lintegral_periodized {s : ℝ} (hs : 0 < s) {l : ℝ≥0∞}
    (hl : 2 ≤ l) (a : Plane) {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, ∑' β : lattice l, F (a + y - β)
      ∂volume.withDensity (fun y => ENNReal.ofReal (heatKernel s y))) =
      ∫⁻ w, ENNReal.ofReal (periodize l (heatKernel s) (w - a)) * F w := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let p : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (heatKernel s z)
  have hp : Measurable p := by
    unfold p heatKernel
    fun_prop
  have hm (β : lattice l) : Measurable (fun y => F (a + y - β)) :=
    hF.comp ((measurable_const.add measurable_id).sub_const (β : Plane))
  rw [lintegral_withDensity_eq_lintegral_mul _ hp (Measurable.tsum hm)]
  change (∫⁻ y, p y * ∑' β : lattice l, F (a + y - β)) = _
  simp_rw [← ENNReal.tsum_mul_left]
  have hmeas (β : lattice l) : AEMeasurable (fun y => p y * F (a + y - β)) volume :=
    (hp.mul (hm β)).aemeasurable
  rw [lintegral_tsum hmeas]
  have he (β : lattice l) :
      (∫⁻ y, p y * F (a + y - β)) = ∫⁻ w, p (w - a + β) * F w := by
    conv_rhs => rw [← lintegral_add_right_eq_self (μ := volume) _ (a - (β : Plane))]
    apply lintegral_congr
    intro y
    congr 1 <;> congr 1 <;> abel
  simp_rw [he]
  have hterm (β : lattice l) : Measurable (fun w => p (w - a + β) * F w) :=
    (hp.comp ((measurable_id.sub_const a).add_const (β : Plane))).mul hF
  rw [← lintegral_tsum (fun β => (hterm β).aemeasurable)]
  apply lintegral_congr
  intro w
  rw [ENNReal.tsum_mul_right]
  congr 1
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  rw [← e.tsum_eq (fun β : lattice l => p (w - a + β))]
  simp only [e, Equiv.coe_fn_mk, ← sub_eq_add_neg, p]
  obtain ⟨C, _, hC⟩ := gauss_periodized_heat_bound hs
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold heatKernel; positivity)
    (hC l hl (w - a)).1).symm

/-- Symmetric displacements cancel the linear part of the Gaussian density
with a summable quadratic upper error. -/
public theorem gauss_heat_symmetric_remainder (x w : Plane) (hw : ‖w‖ ≤ 1) :
    (Real.exp (-‖x + w‖ ^ 2 / 4) + Real.exp (-‖x - w‖ ^ 2 / 4)) / 2 ≤
      Real.exp (-‖x‖ ^ 2 / 4) + 2 * ‖w‖ ^ 2 * Real.exp (-‖x‖ ^ 2 / 16) := by
  let a := ‖x‖ ^ 2
  let b := ‖w‖ ^ 2
  let c := inner ℝ x w
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hb₁ : b ≤ 1 := by
    dsimp only [b]
    nlinarith only [hw, norm_nonneg w]
  have hc : c ^ 2 ≤ a * b := by
    have H := abs_real_inner_le_norm x w
    have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
    simpa only [sq_abs, mul_pow] using H'
  have hplus : ‖x + w‖ ^ 2 = a + b + 2 * c := by
    rw [norm_add_sq_real]
    dsimp only [a, b, c]
    ring
  have hminus : ‖x - w‖ ^ 2 = a + b - 2 * c := by
    rw [norm_sub_sq_real]
    dsimp only [a, b, c]
    ring
  have he : (Real.exp (-‖x + w‖ ^ 2 / 4) + Real.exp (-‖x - w‖ ^ 2 / 4)) / 2 =
      Real.exp (-(a + b) / 4) * Real.cosh (c / 2) := by
    rw [hplus, hminus, show -(a + b + 2 * c) / 4 = -(a + b) / 4 + -(c / 2) by ring,
      show -(a + b - 2 * c) / 4 = -(a + b) / 4 + c / 2 by ring,
      Real.exp_add, Real.exp_add, Real.cosh_eq]
    ring
  rw [he]
  have hcosh : Real.cosh (c / 2) ≤ Real.exp (a * b / 8) :=
    (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by nlinarith only [hc]))
  have hE (t : ℝ) : Real.exp t ≤ 1 + t * Real.exp t := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at H
    linarith only [H]
  have hdecay : Real.exp (-(a + b) / 4 + a * b / 8) ≤ Real.exp (-a / 8) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hb, mul_le_mul_of_nonneg_left hb₁ ha]
  have hA : a / 8 * Real.exp (-a / 8) ≤ 2 * Real.exp (-a / 16) := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a / 16))
      (Real.exp_pos (-a / 8)).le
    rw [← Real.exp_add, show a / 16 + -a / 8 = -a / 16 by ring] at H
    linarith only [H, Real.exp_pos (-a / 8)]
  calc
    _ ≤ Real.exp (-(a + b) / 4) * Real.exp (a * b / 8) :=
      mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    _ ≤ Real.exp (-(a + b) / 4) + b * (a / 8 * Real.exp (-(a + b) / 4 + a * b / 8)) := by
      rw [Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (hE _) (Real.exp_pos _).le).trans_eq (by ring)
    _ ≤ Real.exp (-a / 4) + b * (a / 8 * Real.exp (-a / 8)) :=
      add_le_add (Real.exp_le_exp.mpr (by linarith only [hb]))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdecay (by positivity)) hb)
    _ ≤ Real.exp (-a / 4) + b * (2 * Real.exp (-a / 16)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hA hb) _
    _ = _ := by
      change _ = Real.exp (-a / 4) + 2 * b * Real.exp (-a / 16)
      ring

end KPZ
