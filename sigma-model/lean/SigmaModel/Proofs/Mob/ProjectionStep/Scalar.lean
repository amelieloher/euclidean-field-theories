module

public import SigmaModel.Proofs.Mob.ProjectionStep.Taylor
public import SigmaModel.Defs.Spin.Amplitude

/-! Scalar cancellation and length perturbation in MobProjectionStep, L5313–L5322. -/

public section

namespace SigmaModel.MobProjectionStepTools

open Set

private theorem nu_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ spinNu n 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold spinNu harmonicExponent
  exact div_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith))
    (by linarith)) (by norm_num)

/-- After expanding the angular power, the leading normalization cancels to first order. -/
theorem scalar_cancellation (n : ℕ) (hn : 3 ≤ n) (order : ℝ) (ho : 2 ≤ order) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α ∈ Icc (0 : ℝ) 1,
      |α ^ (order / 2) * (1 - (order / 2) *
          ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n)) -
        α ^ (spinNu n 1 * order)| ≤ C * (1 - α) ^ 2 := by
  let r := order / 2
  let k := (n : ℝ) / ((n : ℝ) - 2)
  let p := spinNu n 1 * order
  let f := fun x : ℝ => x ^ r * (1 - r * ((1 - x ^ k) / n)) - x ^ p
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hk : 0 ≤ k := div_nonneg (by positivity) (by linarith)
  have hp : 0 ≤ p := mul_nonneg (nu_nonneg hn) (by linarith)
  have hc : ContinuousOn f (Icc 0 1) := by
    dsimp [f]
    exact ((Real.continuous_rpow_const hr).mul
      (continuous_const.sub (continuous_const.mul
        ((continuous_const.sub (Real.continuous_rpow_const hk)).div_const _)))).sub
        (Real.continuous_rpow_const hp) |>.continuousOn
  have hs (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) : ContDiffAt ℝ 2 f x := by
    have hd (s : ℝ) : ContDiffAt ℝ 2 (fun y : ℝ => y ^ s) x :=
      Real.contDiffAt_rpow_const_of_ne (by linarith [hx.1])
    dsimp [f]
    exact ((hd r).mul (contDiffAt_const.sub (contDiffAt_const.mul
      ((contDiffAt_const.sub (hd k)).div_const _)))).sub (hd p)
  have hf1 : f 1 = 0 := by simp [f]
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => x ^ s) s 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := s) (Or.inl one_ne_zero))
  have hf' : HasDerivAt f 0 1 := by
    have h := ((hd r).mul
      ((((hd k).const_sub 1).div_const (n : ℝ)).const_mul r |>.const_sub 1)).sub (hd p)
    convert h using 1
    simp only [Real.one_rpow, sub_self, zero_div, mul_zero, sub_zero, mul_one, one_mul,
      neg_div]
    dsimp [r, k, p]
    unfold spinNu harmonicExponent
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  obtain ⟨C, hC, h⟩ := quadratic_taylor_on_nonneg_interval (R := 1) le_rfl hc hs
  refine ⟨C, hC, fun α hα => ?_⟩
  have h' := h α hα
  rw [hf1, hf'.deriv, zero_mul, add_zero, sub_zero] at h'
  convert h' using 1
  ring

/-- Uniform domination of the scalar normalized leading moment, with perturbation of the
mean length as an explicit error. -/
theorem scalar_numerator (n : ℕ) (hn : 3 ≤ n) (order : ℝ) (ho : 2 ≤ order) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α m : ℝ, α ∈ Icc 0 1 → m ∈ Icc 0 1 →
      |α ^ (order / 2) * (1 - (order / 2) *
          ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n)) - m ^ order| ≤
        C * ((1 - α) ^ 2 + |m - α ^ spinNu n 1|) := by
  obtain ⟨C, hC, h⟩ := scalar_cancellation n hn order ho
  refine ⟨max C order, hC.trans (le_max_left _ _), ?_⟩
  intro α m ha hm
  have hz : α ^ spinNu n 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg ha.1 _, Real.rpow_le_one ha.1 ha.2 (nu_nonneg hn)⟩
  have hl := rpow_unit_lipschitz (r := order) (by linarith) hm hz
  rw [← Real.rpow_mul ha.1] at hl
  let A := α ^ (order / 2) * (1 - (order / 2) *
    ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n))
  calc
    |A - m ^ order| ≤ |A - α ^ (spinNu n 1 * order)| +
        |m ^ order - α ^ (spinNu n 1 * order)| := abs_sub_le .. |>.trans_eq (by rw [abs_sub_comm
          (α ^ (spinNu n 1 * order))])
    _ ≤ C * (1 - α) ^ 2 + order * |m - α ^ spinNu n 1| := add_le_add (h α ha) hl
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _

end SigmaModel.MobProjectionStepTools
