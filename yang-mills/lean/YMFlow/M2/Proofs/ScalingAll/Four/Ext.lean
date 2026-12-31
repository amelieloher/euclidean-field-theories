module

public import YMFlow.M2.Proofs.ScalingAll.Four.L1
public import YMFlow.M2.Proofs.ScalingAll.Four.Per
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.XU1

/-!
# From almost everywhere on `[-π,π]⁴` to everywhere

Absolutely convergent trigonometric series `Σ_y c_y e^{ik·y}` are continuous and `2π`-periodic; if their
coefficients are those of an integrable `φ`, they equal `φ` a.e. (uniqueness), and an a.e. bound by a
continuous periodic function holds everywhere.
-/

public section

noncomputable section

open MeasureTheory Complex

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

theorem subset_closure_interior_kbox : kbox ⊆ closure (interior kbox) := by
  have hc : Convex ℝ kbox := convex_Icc _ _
  have hne : (interior kbox).Nonempty :=
    ⟨0, Lib.Torus.mem_interior_kbox.2 fun i => ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩⟩
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure

/-- A continuous `2π`-periodic inequality which holds a.e. on `[-π,π]⁴` holds everywhere. -/
theorem le_of_ae {S B : (Dir → ℝ) → ℝ} (hS : Continuous S) (hB : Continuous B)
    (hSp : ∀ k z, S (Lib.Torus.shiftK k z) = S k) (hBp : ∀ k z, B (Lib.Torus.shiftK k z) = B k)
    (h : ∀ᵐ k ∂μk, S k ≤ B k) (k : Dir → ℝ) : S k ≤ B k := by
  have hint : ∀ k ∈ interior kbox, S k ≤ B k := by
    intro k hk
    by_contra hlt'
    have hlt : B k < S k := not_le.1 hlt'
    have hU : IsOpen ({k | B k < S k} ∩ interior kbox) := (isOpen_lt hB hS).inter isOpen_interior
    have hpos : 0 < volume ({k | B k < S k} ∩ interior kbox) := hU.measure_pos volume ⟨k, hlt, hk⟩
    have h' := (ae_restrict_iff' (measurableSet_Icc : MeasurableSet kbox)).1 h
    have h1 : volume {x : Dir → ℝ | ¬ (x ∈ kbox → S x ≤ B x)} = 0 := ae_iff.1 h'
    have h0 : volume ({k | B k < S k} ∩ interior kbox) = 0 :=
      measure_mono_null (fun x hx => fun hx' => not_le.2 hx.1 (hx' (interior_subset hx.2))) h1
    exact hpos.ne' h0
  have hbox : ∀ k ∈ kbox, S k ≤ B k := fun k hk =>
    (closure_minimal hint (isClosed_le hS hB)) (subset_closure_interior_kbox hk)
  obtain ⟨k', hk', z, rfl⟩ := Lib.Torus.exists_shift k
  rw [hSp, hBp]
  exact hbox k' hk'

theorem continuous_tser {c : Pt ℤ → ℂ} (hc : Summable fun y => ‖c y‖) : Continuous (Lib.Torus.tser c) := by
  unfold Lib.Torus.tser
  refine continuous_tsum (fun y => continuous_const.mul (continuous_ewave y)) hc (fun y k => ?_)
  rw [norm_mul, norm_ewave, mul_one]

theorem tser_shift (c : Pt ℤ → ℂ) (k : Dir → ℝ) (z : Pt ℤ) : Lib.Torus.tser c (Lib.Torus.shiftK k z) = Lib.Torus.tser c k := by
  simp only [Lib.Torus.tser, Lib.Torus.ewave_shift]

theorem norm_tser_le {c : Pt ℤ → ℂ} (hc : Summable fun y => ‖c y‖) (k : Dir → ℝ) :
    ‖Lib.Torus.tser c k‖ ≤ ∑' y, ‖c y‖ := by
  unfold Lib.Torus.tser
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun y => ?_))
  · exact hc.congr fun y => by rw [norm_mul, norm_ewave, mul_one]
  · rw [norm_mul, norm_ewave, mul_one]

theorem integrableOn_tser {c : Pt ℤ → ℂ} (hc : Summable fun y => ‖c y‖) : IntegrableOn (Lib.Torus.tser c) kbox :=
  integrableOn_kbox_of_bound (continuous_tser hc).aestronglyMeasurable (norm_tser_le hc)

/-- The coefficients of `tser c`. -/
theorem integral_tser {c : Pt ℤ → ℂ} (hc : Summable fun y => ‖c y‖) (x : Pt ℤ) :
    ∫ k in kbox, ewave k x * Lib.Torus.tser c k = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * c (-x) := by
  have h := integral_tsum_mul hc (fun y q => ewave q y) continuous_ewave
    (fun y q => (norm_ewave q y).le) (g := fun q => ewave q x)
    (integrableOn_kbox_of_bound (continuous_ewave x).aestronglyMeasurable
      (fun q => (norm_ewave q x).le))
  have e1 : ∫ k in kbox, ewave k x * Lib.Torus.tser c k =
      ∫ q in kbox, (∑' y, c y * ewave q y) * ewave q x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Lib.Torus.tser]
    ring
  rw [e1, h, tsum_eq_single (-x)]
  · simp_rw [← ewave_add, neg_add_cancel, Lib.SUChart.integral_wave_box]
    simp only [if_true]
    ring
  · intro y hy
    simp_rw [← ewave_add, Lib.SUChart.integral_wave_box]
    rw [if_neg, mul_zero]
    intro h0
    exact hy (eq_neg_of_add_eq_zero_left h0)

/-- **Uniqueness**: a series whose coefficients are those of `φ` equals `φ` a.e. -/
theorem tser_ae_eq {c : Pt ℤ → ℂ} (hc : Summable fun y => ‖c y‖) {φ : (Dir → ℝ) → ℂ}
    (hφ : IntegrableOn φ kbox)
    (hcoef : ∀ x, ∫ k in kbox, ewave k x * φ k = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * c (-x)) :
    ∀ᵐ k ∂μk, Lib.Torus.tser c k = φ k := by
  have h := ae_zero_of_coeff ((integrableOn_tser hc).sub hφ) (fun x => by
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub (Lib.Torus.integrable_ewave_mul (integrableOn_tser hc) x) (Lib.Torus.integrable_ewave_mul hφ x),
      integral_tser hc, hcoef, sub_self])
  filter_upwards [h] with k hk
  exact sub_eq_zero.1 hk

/-- An a.e. bound of `φ` by a continuous periodic `B` bounds the series everywhere. -/
theorem tser_bound {c : Pt ℤ → ℂ} (hc : Summable fun y => ‖c y‖) {φ : (Dir → ℝ) → ℂ}
    (hφ : IntegrableOn φ kbox)
    (hcoef : ∀ x, ∫ k in kbox, ewave k x * φ k = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * c (-x))
    {B : (Dir → ℝ) → ℝ} (hB : Continuous B) (hBp : ∀ k z, B (Lib.Torus.shiftK k z) = B k)
    (hφB : ∀ᵐ k ∂μk, ‖φ k‖ ≤ B k) (k : Dir → ℝ) : ‖Lib.Torus.tser c k‖ ≤ B k :=
  le_of_ae (continuous_tser hc).norm hB (fun k z => by rw [tser_shift]) hBp
    (by filter_upwards [tser_ae_eq hc hφ hcoef, hφB] with k h1 h2; rw [h1]; exact h2) k

end YMFlow.M2.Proofs.ScalingAll
