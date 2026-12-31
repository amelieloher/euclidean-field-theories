module

public import KPZ.Proofs.Sec06.Expansion.FreeLaw
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential

/-! Scale separation and Gaussian tails for the plane comparison,
Steps 4 and 5 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

/-- Gaussian tail for the free position law, from comparison with the
density at twice the smoothing time. -/
public theorem freePositionLaw_tail {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) :
    freePositionLaw s {x | R < ‖x‖} ≤ ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / (4 * s))) := by
  let S : Set Plane := {x | R < ‖x‖}
  let C := 2 * Real.exp (-(R ^ 2) / (4*s))
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hC : 0 ≤ C := by positivity
  have h₂s : 0 < 2 * s := by positivity
  let _ := freePositionLaw_probability h₂s
  have hpt (x : Plane) (hx : x ∈ S) : heatKernel s x ≤ C * heatKernel (2 * s) x := by
    have hexponent : -(‖x‖ ^ 2) / (2 * s) ≤ -(R ^ 2) / (4 * s) +
        -(‖x‖ ^ 2) / (2 * (2 * s)) := by
      have hR' : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR hx.le 2
      have h : 0 < 4 * s := by positivity
      have hrew : -(‖x‖ ^ 2) / (2 * s) = (-(‖x‖ ^ 2) - ‖x‖ ^ 2) / (4 * s) := by
        field_simp [hs.ne']; ring
      rw [hrew, show 2 * (2 * s) = 4 * s by ring, ← add_div]
      apply div_le_div_of_nonneg_right _ h.le
      linarith only [hR']
    dsimp only [C, heatKernel]
    have he : 2 * Real.exp (-(R ^ 2) / (4 * s)) *
        ((2 * Real.pi * (2 * s))⁻¹ * Real.exp (-(‖x‖ ^ 2) / (2 * (2 * s)))) =
        (2 * Real.pi * s)⁻¹ *
          Real.exp (-(R ^ 2) / (4 * s) + -(‖x‖ ^ 2) / (2 * (2 * s))) := by
      rw [Real.exp_add]
      field_simp [hs.ne', Real.pi_ne_zero]
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)
  have hm : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel (2*s) x)) := by
    unfold heatKernel
    fun_prop
  rw [freePositionLaw, withDensity_apply _ hS]
  calc
    _ ≤ ∫⁻ x in S, ENNReal.ofReal C * ENNReal.ofReal (heatKernel (2*s) x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hpt x hx)
    _ = ENNReal.ofReal C * freePositionLaw (2*s) S := by
      rw [lintegral_const_mul _ hm, freePositionLaw, withDensity_apply _ hS]
    _ ≤ _ := mul_le_of_le_one_right' (prob_le_one : freePositionLaw (2*s) S ≤ 1)

/-- The Gaussian exit estimate used in comparing finitely many sampled positions.
Only the marginal laws enter, so the estimate also applies to a tuple of
positions at several times along the same paths. -/
public theorem sampledGaussian_exit {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → Plane) (s : Fin n → ℝ)
    (hX : ∀ i, Measurable (X i)) (hLaw : ∀ i, Q.map (X i) = freePositionLaw (s i))
    {S R : ℝ} (hR : 0 ≤ R) (hS : ∀ i, 0 < s i ∧ s i ≤ S) :
    Q (⋃ i, {ω | R < ‖X i ω‖}) ≤ ENNReal.ofReal (2 * n * Real.exp (-(R ^ 2) / (4 * S))) := by
  have hmeas : MeasurableSet {x : Plane | R < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  calc
    _ ≤ ∑' i : Fin n, Q {ω | R < ‖X i ω‖} := measure_iUnion_le _
    _ = ∑ i : Fin n, Q {ω | R < ‖X i ω‖} := tsum_fintype _
    _ ≤ ∑ _ : Fin n, ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / (4*S))) := by
      apply Finset.sum_le_sum
      intro i _
      have h := freePositionLaw_tail (hS i).1 hR
      change Q ((X i) ⁻¹' {x : Plane | R < ‖x‖}) ≤ _
      rw [← Measure.map_apply (hX i) hmeas, hLaw]
      refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (by norm_num)))
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (hS i).1)
        (mul_le_mul_of_nonneg_left (hS i).2 (by norm_num))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      ring

/-- With the cutoff of Step 4 of the proof of Theorem 6.4, all smoothing intervals through
the truncation length lie strictly below the torus time scale. -/
public theorem schedule_before_torus_scale {l : ℝ≥0∞} (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {N : ℕ}
    (hL : (2 : ℝ) ^ (N + 2) ≤ l.toReal) (i : ℕ) (hi : i ≤ N) :
    smoothingSchedule l T i = (2 : ℝ) ^ i * (1 + T) := by
  have hL₁ : 1 ≤ l.toReal := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hL
  have hl : 1 ≤ l := by
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hL₁
  induction i with
  | zero => simp only [smoothingSchedule, pow_zero, one_mul]
  | succ i ih =>
    have hpow : smoothingSchedule l T i ≤ l.toReal :=
      (terminalSchedule_bounds hl hlt hT i).2.trans
        ((pow_le_pow_right₀ (by norm_num) (by omega : i + 1 ≤ N + 2)).trans hL)
    have hsq : l.toReal ≤ l.toReal ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right ENNReal.toReal_nonneg hL₁
    rw [smoothingSchedule, min_eq_left (hpow.trans hsq), ih (by omega), pow_succ]
    ring

/-- The cutoff condition of Step 4 of the proof of Theorem 6.4 selects the annular branch
in every rescaled interval whose exponent is bounded by the chosen maximum. -/
public theorem annular_after_rescale {d a α A : ℝ} (hd : 0 ≤ d) (ha : 1 ≤ a)
    {N : ℕ} (hα : α ≤ A) (h : 2 * d ≤ Real.exp (-(A * N))) :
    2 * (d / a) ≤ Real.exp (-(α * N)) := by
  calc
    _ ≤ 2 * d := mul_le_mul_of_nonneg_left (div_le_self hd ha) (by norm_num)
    _ ≤ _ := h
    _ ≤ _ := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg N)))

end KPZ.Expansion
