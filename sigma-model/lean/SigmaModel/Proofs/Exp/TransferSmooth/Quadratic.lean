module

public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import SigmaModel.Proofs.Bg.Gauss.Jets.Exponential

/-! Quadratic Gaussian domination for `DensityTransferSmooth` (L1509–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Bg

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive quadratic form has a strictly positive minimum on the unit sphere. -/
theorem quadratic_coercive [ProperSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ v ≠ 0, 0 < B v v) : ∃ a : ℝ, 0 < a ∧ ∀ v, a * ‖v‖ ^ 2 ≤ B v v := by
  let q := fun v => B v v
  have hq : Continuous q := B.continuous.clm_apply continuous_id
  have hn (v : E) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases he : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨v, hv, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn he hq.continuousOn
    have hv0 : v ≠ 0 := by intro hz; simp [hz] at hv
    refine ⟨q v, h v hv0, fun w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    let w' := ‖w‖⁻¹ • w
    have hw' : w' ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hn w hw
    have hh : q v ≤ q w' := hmin hw'
    have hscale : q w' = ‖w‖⁻¹ ^ 2 * q w := by
      simp only [q, w', map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hscale] at hh
    have H := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖w‖)
    rw [mul_comm (‖w‖⁻¹ ^ 2) (q w), mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_pow, mul_one] at H
    exact H
  · refine ⟨1, zero_lt_one, fun w => ?_⟩
    have hw : w = 0 := by
      by_contra hw
      exact he ⟨‖w‖⁻¹ • w, by rw [Metric.mem_sphere, dist_zero_right, hn w hw]⟩
    simp [hw]

/-- A quadratic exponent has polynomially bounded logarithmic derivatives. -/
theorem quadratic_jet_bound (B : E →L[ℝ] E →L[ℝ] ℝ) (r : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : P → E) (x : P) (t : ℝ), 0 ≤ t →
      ContDiffAt ℝ r f x →
      (∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ K * (1 + t)) →
      jetNorm r (fun y => B (f y) (f y) - B (f x) (f x)) x ≤ C * (1 + t ^ 2) := by
  let D := ‖B‖ * (2 : ℝ) ^ r * K ^ 2 * 2
  refine ⟨max 1 ((r + 1 : ℝ) * D), le_max_left _ _, ?_⟩
  intro f x t ht hf hj
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsm : ContDiffAt ℝ r (fun y => B (f y) (f y)) x :=
    (B.contDiff.contDiffAt.comp x hf).clm_apply hf
  have hjet (j : ℕ) (hj' : j ≤ r) :
      ‖iteratedFDeriv ℝ j (fun y => B (f y) (f y)) x‖ ≤ D * (1 + t ^ 2) := by
    have hh := ChartEstimates.normBilinearAt B
      (hf.of_le (by exact_mod_cast hj')) (hf.of_le (by exact_mod_cast hj'))
    have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    refine hh.trans ?_
    calc
      _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (K * (1 + t)) * (K * (1 + t)) := by
        gcongr with i hi
        · exact hj i (by have := Finset.mem_range.mp hi; omega)
        · exact hj (j - i) (by omega)
      _ = ‖B‖ * 2 ^ j * K ^ 2 * (1 + t) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
        ring
      _ ≤ D * (1 + t ^ 2) := by
        dsimp [D]
        have hpow : (2 : ℝ) ^ j ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hj'
        calc
          _ ≤ ‖B‖ * 2 ^ r * K ^ 2 * (1 + t) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (t - 1),
            mul_nonneg (show 0 ≤ ‖B‖ * 2 ^ r * K ^ 2 by positivity) (sq_nonneg (t - 1))]
  have h := ChartEstimates.jetLeOfDerivatives (r := r)
      (f := fun y => B (f y) (f y) - B (f x) (f x)) (x := x)
      (C := D * (1 + t ^ 2)) (by positivity) (fun j hj' => by
        by_cases hz : j = 0
        · subst j
          simp only [norm_iteratedFDeriv_zero, sub_self, norm_zero]
          positivity
        · rw [ChartEstimates.derivativeSubConstant hz (hsm.of_le (by exact_mod_cast hj'))]
          exact hjet j hj')
  exact h.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end SigmaModel.TransferSmooth
