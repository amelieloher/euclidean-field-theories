module

public import YMFlow.M3.Proofs.VacuumGraphs.LapPoly
public import YMFlow.Lib.Laplace.RO1

/-!
# Minus the logarithm of a Laplace integral to order `β⁻¹`

`lap_log`: under `LapData f u w R`, for `β = s⁻²` and small `s > 0`, the integral
`lapInt f u w R β = ∫_R exp(-(βf + u + β⁻¹w))` is positive and
`-log lapInt = -d log s - log Z₀ + s² coefLap + O(s³)`, where `d = card ι`, `Z₀ = ∫ e^{-Y₀}` and
`coefLap = ∫ e^{-Y₀}(Y₂ - Y₁²/2) / Z₀` (the Taylor coefficients `Ylap`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory Finset YMFlow.Lib.Laplace

variable {ι : Type} [Fintype ι]

/-- The Laplace integral `∫_R exp(-(βf + u + β⁻¹w))`. -/
def lapInt (f u w : EuclideanSpace ℝ ι → ℝ) (R : Set (EuclideanSpace ℝ ι)) (β : ℝ) : ℝ :=
  ∫ x in R, Real.exp (-(β * f x + u x + β⁻¹ * w x))

/-- The integral in the scaled variable. -/
def Jscal (f u w : EuclideanSpace ℝ ι → ℝ) (R : Set (EuclideanSpace ℝ ι)) (s : ℝ) : ℝ :=
  ∫ y, (Sscal R s).indicator (fun y => Real.exp (-Yscal f u w s y)) y

/-- `Z₀ = ∫ e^{-Y₀}`. -/
def Zlap (f u w : EuclideanSpace ℝ ι → ℝ) : ℝ := ∫ y, Real.exp (-Ylap f u w 0 y)

/-- The coefficient of `β⁻¹`: `∫ e^{-Y₀}(Y₂ - Y₁²/2) / ∫ e^{-Y₀}`. -/
def coefLap (f u w : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  (∫ y, Real.exp (-Ylap f u w 0 y) * (Ylap f u w 2 y - Ylap f u w 1 y ^ 2 / 2)) / Zlap f u w

theorem lapInt_scal (f u w : EuclideanSpace ℝ ι → ℝ) {R : Set (EuclideanSpace ℝ ι)} (hR : MeasurableSet R)
    {s : ℝ} (hs : 0 < s) : lapInt f u w R ((s ^ 2)⁻¹) = s ^ Fintype.card ι * Jscal f u w R s := by
  unfold lapInt Jscal
  rw [← integral_indicator hR]
  set g : EuclideanSpace ℝ ι → ℝ := fun x => Real.exp (-((s ^ 2)⁻¹ * f x + u x + ((s ^ 2)⁻¹)⁻¹ * w x))
  have h := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ ι)) (R.indicator g) s
  rw [finrank_euclideanSpace] at h
  have e : ∀ y : EuclideanSpace ℝ ι,
      R.indicator g (s • y) = (Sscal R s).indicator (fun y => Real.exp (-Yscal f u w s y)) y := by
    intro y
    by_cases hy : s • y ∈ R
    · have hy' : y ∈ Sscal R s := hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      simp only [g, Yscal, inv_inv]
    · have hy' : y ∉ Sscal R s := hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  simp_rw [e] at h
  have hpos : 0 < s ^ Fintype.card ι := by positivity
  rw [h, smul_eq_mul, abs_of_pos (inv_pos.2 hpos), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- The logarithm of `J = Z₀(1 - s²c) + O(s³)`. -/
theorem log_expand {Z0 J s c C : ℝ} (hZ : 0 < Z0) (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hsmall : (|c| + C / Z0) * s ≤ 1 / 2) (hJ : |J - Z0 * (1 - s ^ 2 * c)| ≤ C * s ^ 3) :
    0 < J ∧ |-Real.log J - (-Real.log Z0 + s ^ 2 * c)| ≤ (2 * (|c| + C / Z0) ^ 2 + C / Z0) * s ^ 3 := by
  set w := J / Z0 - 1 with hw
  set A := |c| + C / Z0 with hA
  have hCZ : 0 ≤ C / Z0 := div_nonneg hC hZ.le
  have hJw : J = Z0 * (1 + w) := by rw [hw]; field_simp; ring
  have hw1 : |w + s ^ 2 * c| ≤ C / Z0 * s ^ 3 := by
    have e : w + s ^ 2 * c = (J - Z0 * (1 - s ^ 2 * c)) / Z0 := by rw [hw]; field_simp; ring
    rw [e, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    calc _ ≤ C * s ^ 3 := hJ
      _ = C / Z0 * s ^ 3 * Z0 := by field_simp
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith [pow_pos hs 2]
  have hwA : |w| ≤ A * s ^ 2 := by
    have h1 : |w| ≤ |w + s ^ 2 * c| + |s ^ 2 * c| := by
      have := abs_sub (w + s ^ 2 * c) (s ^ 2 * c); simpa using this
    rw [abs_mul, abs_of_pos (pow_pos hs 2)] at h1
    have h2 : C / Z0 * s ^ 3 ≤ C / Z0 * s ^ 2 := mul_le_mul_of_nonneg_left hs3 hCZ
    nlinarith
  have hwh : |w| ≤ 1 / 2 := by
    have : A * s ^ 2 ≤ A * s := mul_le_mul_of_nonneg_left hs2 (by positivity)
    linarith
  have h1w : 0 < 1 + w := by linarith [neg_abs_le w]
  have hJ0 : 0 < J := by rw [hJw]; positivity
  refine ⟨hJ0, ?_⟩
  have hlog := log_taylor 1 w hwh
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.cast_zero, div_zero, zero_mul,
    zero_add, pow_one, Nat.cast_one, div_one, neg_mul, one_mul] at hlog
  have e2 : -Real.log J - (-Real.log Z0 + s ^ 2 * c) = (-Real.log (1 + w) + w) - (w + s ^ 2 * c) := by
    rw [hJw, Real.log_mul hZ.ne' h1w.ne']; ring
  rw [e2]
  have hw2 : |w| ^ 2 ≤ (A * s ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hwA 2
  have hs4 : s ^ 4 ≤ s ^ 3 := by nlinarith [pow_pos hs 3]
  calc _ ≤ |-Real.log (1 + w) + w| + |w + s ^ 2 * c| := abs_sub _ _
    _ ≤ 2 * |w| ^ (1 + 1) + C / Z0 * s ^ 3 := by
        refine add_le_add ?_ hw1
        have : -Real.log (1 + w) + w = -Real.log (1 + w) - -w := by ring
        rw [this]; exact hlog
    _ ≤ 2 * (A ^ 2 * s ^ 4) + C / Z0 * s ^ 3 := by nlinarith
    _ ≤ 2 * (A ^ 2 * s ^ 3) + C / Z0 * s ^ 3 := by gcongr
    _ = (2 * A ^ 2 + C / Z0) * s ^ 3 := by ring

theorem Zlap_mul_coef (f u w : EuclideanSpace ℝ ι → ℝ) (hZ : 0 < Zlap f u w) (s : ℝ) :
    Zlap f u w * (1 - s ^ 2 * coefLap f u w) = (∫ y, Real.exp (-Ylap f u w 0 y)) +
      s ^ 2 * ∫ y, Real.exp (-Ylap f u w 0 y) * (Ylap f u w 1 y ^ 2 / 2 - Ylap f u w 2 y) := by
  have e : (fun y => Real.exp (-Ylap f u w 0 y) * (Ylap f u w 1 y ^ 2 / 2 - Ylap f u w 2 y)) =
      fun y => -(Real.exp (-Ylap f u w 0 y) * (Ylap f u w 2 y - Ylap f u w 1 y ^ 2 / 2)) := by
    funext y; ring
  rw [e, integral_neg]
  unfold coefLap
  rw [← Zlap]
  field_simp
  ring_nf

/-- **Minus the logarithm of the Laplace integral** to order `s² = β⁻¹`, with an error `O(s³)`. -/
theorem lap_log {f u w : EuclideanSpace ℝ ι → ℝ} {R : Set (EuclideanSpace ℝ ι)} (h : LapData f u w R) :
    ∃ C s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → 0 < lapInt f u w R ((s ^ 2)⁻¹) ∧
      |-Real.log (lapInt f u w R ((s ^ 2)⁻¹)) -
        (-(Fintype.card ι * Real.log s) + -Real.log (Zlap f u w) + s ^ 2 * coefLap f u w)| ≤ C * s ^ 3 := by
  obtain ⟨c₀, C₀, C₁, C₂, ρ, hc₀, hρ, hH⟩ := lapHyp h
  obtain ⟨C, s₂, hs₂, hs₂1, hest⟩ :=
    laplace_estimate (ι := ι) 2 (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) hc₀ hρ one_pos
  obtain ⟨D, -, hD⟩ := integral_Y0_polyP (ι := ι) 2 (C₀ := C₀) (C₁ := C₁) hc₀
  have hint := (hD (Ylap f u w) hH.1 hH.2.1 hH.2.2.1 0).1
  simp only [polyP_two_zero, mul_one] at hint
  have hZ : 0 < Zlap f u w := integral_exp_pos hint
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set A := |coefLap f u w| + C' / Zlap f u w with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * A ^ 2 + C' / Zlap f u w, min s₂ (1 / (2 * (A + 1))), lt_min hs₂ (by positivity), ?_⟩
  intro s hs hs0
  have hss : s ≤ s₂ := hs0.trans (min_le_left _ _)
  have hsA : s ≤ 1 / (2 * (A + 1)) := hs0.trans (min_le_right _ _)
  have hJ : |Jscal f u w R s - Zlap f u w * (1 - s ^ 2 * coefLap f u w)| ≤ C' * s ^ 3 := by
    have := hest (Yscal f u w) (Ylap f u w) (Sscal R) hH s hs hss
    rw [lap_sum_eq] at this
    rw [Zlap_mul_coef f u w hZ]
    exact this.trans (by gcongr; exact le_max_left _ _)
  have hsmall : A * s ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hsA
    nlinarith
  obtain ⟨hJ0, hlog⟩ := log_expand hZ hs (hss.trans hs₂1) hC'0 hsmall hJ
  have hpow : 0 < s ^ Fintype.card ι := by positivity
  rw [lapInt_scal f u w h.meas hs]
  refine ⟨mul_pos hpow hJ0, ?_⟩
  rw [Real.log_mul hpow.ne' hJ0.ne', Real.log_pow]
  have e : -(↑(Fintype.card ι) * Real.log s + Real.log (Jscal f u w R s)) -
      (-(↑(Fintype.card ι) * Real.log s) + -Real.log (Zlap f u w) + s ^ 2 * coefLap f u w) =
      -Real.log (Jscal f u w R s) - (-Real.log (Zlap f u w) + s ^ 2 * coefLap f u w) := by ring
  rw [e]
  exact hlog

end YMFlow.M3.Proofs.VacuumGraphs
