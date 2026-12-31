module

public import KPZ.Defs.Sec08
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Disks and the free bridge density for the concentration argument

The packing of the disks and the lower bound on the free density in
the proof of Lemma 9.8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

theorem concentration_cut_density {u s R a : ℝ} (hu : 0 < u) (hs : 0 < s)
    {z : Fin 2 → Plane}
    (hx : ‖z 0‖ ≤ R) (hy : ‖z 1‖ ≤ R) (hxy : ‖z 1 - z 0‖ ^ 2 ≤ s)
    (ha : R ^ 2 / u ≤ a) :
    Real.exp (-(a + 1 / 2)) / ((2 * Real.pi) ^ 2 * (u * s)) ≤
      bridgeCutDensity ![0, u, u + s, 2 * u + s] 0 0 z := by
  have he : bridgeCutDensity ![0, u, u + s, 2 * u + s] 0 0 z =
      ((2 * u + s) / ((2 * Real.pi) ^ 2 * u ^ 2 * s)) *
        Real.exp (-(‖z 0‖ ^ 2 / (2 * u) + ‖z 1 - z 0‖ ^ 2 / (2 * s) +
          ‖z 1‖ ^ 2 / (2 * u))) := by
    rw [bridgeCutDensity, Fin.prod_univ_three]
    change (heatKernel (u - 0) (z 0 - 0) *
      heatKernel (u + s - u) (z 1 - z 0) *
        heatKernel (2 * u + s - (u + s)) (0 - z 1)) / heatKernel (2 * u + s - 0) (0 - 0) = _
    have hds : u + s - u = s := by ring
    have hdu : 2 * u + s - (u + s) = u := by ring
    simp only [hds, hdu, sub_zero, zero_sub, norm_neg, heatKernel, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      neg_zero, Real.exp_zero, mul_one]
    rw [show -(‖z 0‖ ^ 2 / (2 * u) + ‖z 1 - z 0‖ ^ 2 / (2 * s) +
      ‖z 1‖ ^ 2 / (2 * u)) = -‖z 0‖ ^ 2 / (2 * u) + -‖z 1 - z 0‖ ^ 2 / (2 * s) +
      -‖z 1‖ ^ 2 / (2 * u) by ring, Real.exp_add, Real.exp_add]
    field_simp [Real.pi_ne_zero, hu.ne', hs.ne', show 2 * u + s ≠ 0 by positivity]
  rw [he, div_eq_inv_mul]
  apply mul_le_mul
  · have hden : 0 < (2 * Real.pi) ^ 2 * (u * s) := by positivity
    have hden' : 0 < (2 * Real.pi) ^ 2 * u ^ 2 * s := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hden hden']
    have hfac : 0 < (2 * Real.pi) ^ 2 * u * s := by positivity
    calc
      _ = ((2 * Real.pi) ^ 2 * u * s) * u := by ring
      _ ≤ ((2 * Real.pi) ^ 2 * u * s) * (2 * u + s) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu, hs]) hfac.le
      _ = _ := by ring
  · apply Real.exp_le_exp.mpr
    have hx' := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      (by positivity : 0 ≤ 2 * u)
    have hy' := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy 2)
      (by positivity : 0 ≤ 2 * u)
    have hxy' := div_le_div_of_nonneg_right hxy (by positivity : 0 ≤ 2 * s)
    have hhalf : s / (2 * s) = 1 / 2 := by field_simp
    rw [hhalf] at hxy'
    have hRsplit : R ^ 2 / (2 * u) + R ^ 2 / (2 * u) = R ^ 2 / u := by ring
    linarith only [hx', hy', hxy', ha, hRsplit]
  · positivity
  · positivity

theorem concentration_trial_pair_volume {s : ℝ} (hs : 0 < s) (o : Plane) :
    volume.real {z : Fin 2 → Plane |
        z 0 ∈ Metric.closedBall o (Real.sqrt s / 2) ∧
        z 1 ∈ Metric.closedBall o (Real.sqrt s / 2)} = (Real.pi * s / 4) ^ 2 := by
  let e : (Fin 2 → Plane) ≃ᵐ Plane × Plane := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow Plane
  let B := Metric.closedBall o (Real.sqrt s / 2)
  change volume.real (e ⁻¹' (B ×ˢ B)) = _
  rw [measureReal_def]
  have hB : MeasurableSet B := measurableSet_closedBall
  have hv := he.measure_preimage (hB.prod hB).nullMeasurableSet
  rw [hv, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, EuclideanSpace.volume_closedBall]
  have hr : 0 ≤ Real.sqrt s / 2 := by positivity
  simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, Real.sq_sqrt Real.pi_pos.le]
  have hΓ : Real.Gamma (2 / 2 + 1) = 1 := by
    rw [show (2 / 2 + 1 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one, mul_one]
  rw [hΓ, div_one, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hsq := Real.sq_sqrt hs.le
  rw [div_pow, hsq]
  ring

theorem concentration_grid {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) :
    ∃ n : ℕ, 0 < n ∧ 1 / q ^ 2 ≤ (Fintype.card (Fin n × Fin n) : ℝ) ∧
      ∃ o : Fin n × Fin n → Plane,
        (∀ i, ‖o i‖ ≤ 10 * ρ / q) ∧
        ∀ ⦃i j⦄, i ≠ j → 5 * ρ ≤ dist (o i) (o j) := by
  let n := ⌈1 / q⌉₊
  have hn : (0 : ℝ) < n := (one_div_pos.mpr hq).trans_le (Nat.le_ceil _)
  have hn' : 0 < n := Nat.cast_pos.mp hn
  refine ⟨n, hn', ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← pow_two]
    have h := pow_le_pow_left₀ (one_div_pos.mpr hq).le (Nat.le_ceil (1 / q)) 2
    simpa only [one_div_pow] using h
  let o : Fin n × Fin n → Plane := fun ij =>
    PiLp.single 2 0 (5 * ρ * ij.1.val) + PiLp.single 2 1 (5 * ρ * ij.2.val)
  refine ⟨o, ?_, ?_⟩
  · intro i
    have hc (j : Fin n) : (j.val : ℝ) ≤ 1 / q := by
      have hh := Nat.ceil_lt_add_one ((one_div_pos.mpr hq).le)
      have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      linarith only [hj, hh]
    have hcomp (j : Fin n) : ‖(5 * ρ * j.val : ℝ)‖ ≤ 5 * ρ * (1 / q) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hc j) (by positivity)
    calc
      ‖o i‖ ≤ ‖(5 * ρ * i.1.val : ℝ)‖ + ‖(5 * ρ * i.2.val : ℝ)‖ := by
        simpa only [o, PiLp.norm_single] using norm_add_le
          (PiLp.single 2 0 (5 * ρ * i.1.val) : Plane) (PiLp.single 2 1 (5 * ρ * i.2.val))
      _ ≤ _ := by linarith only [hcomp i.1, hcomp i.2, show 5 * ρ * (1 / q) +
        5 * ρ * (1 / q) = 10 * ρ / q by ring]
  · intro i j hij
    have H (a b : Fin n) (hab : a ≠ b) : 5 * ρ ≤ ‖(5 * ρ * a.val - 5 * ρ * b.val : ℝ)‖ := by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 5 * ρ)]
      have hgap : 1 ≤ |(a.val : ℝ) - b.val| := by
        rcases lt_or_gt_of_ne hab with hab' | hab'
        · have hh : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hab'
          rw [abs_of_nonpos (by linarith only [hh])]
          linarith only [hh]
        · have hh : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast hab'
          rw [abs_of_nonneg (by linarith only [hh])]
          linarith only [hh]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 5 * ρ)
    rw [dist_eq_norm]
    by_cases h : i.1 = j.1
    · have h' : i.2 ≠ j.2 := fun hh => hij (Prod.ext h hh)
      refine (H _ _ h').trans ?_
      simpa [o, PiLp.single_apply] using PiLp.norm_apply_le (o i - o j) 1
    · refine (H _ _ h).trans ?_
      simpa [o, PiLp.single_apply] using PiLp.norm_apply_le (o i - o j) 0

end KPZ
