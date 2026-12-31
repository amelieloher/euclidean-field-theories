module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Scalar iteration and telescoping for CountDoubling, L7269–L7275. -/

public section

open Filter
open scoped Topology

namespace SigmaModel.CountDoublingTools

/-- A quadratic recurrence gives decay at the doubling scale. -/
theorem quadratic_decay (J : ℕ → ℝ) (h0 : ∀ i, 0 ≤ J i)
    (hinit : J 0 ≤ 1 / 100) (hstep : ∀ i, J i ≤ 1 / 100 →
      J (i + 1) ≤ 36 * J i ^ 2) :
    ∀ i, J i ≤ 1 / 100 ∧ J i ≤ Real.exp (-(Real.log 2 * (2 : ℝ) ^ i)) / 36 := by
  intro i
  induction i with
  | zero =>
    refine ⟨hinit, ?_⟩
    simp only [pow_zero, mul_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith
  | succ i ih =>
    have h := hstep i ih.1
    have hs := pow_le_pow_left₀ (h0 i) ih.1 2
    have he := pow_le_pow_left₀ (h0 i) ih.2 2
    refine ⟨by linarith only [h, hs], ?_⟩
    rw [pow_succ, show -(Real.log 2 * ((2 : ℝ) ^ i * 2)) =
      -(Real.log 2 * (2 : ℝ) ^ i) + -(Real.log 2 * (2 : ℝ) ^ i) by ring, Real.exp_add]
    nlinarith only [h, he]

/-- A bound on successive dyadic increments can be telescoped to a zero
normalized limit. -/
theorem telescope_bound (G : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ i, 4 * G i - G (i + 1) ≤ 3 * M)
    (hlim : Tendsto (fun i : ℕ => G i / (4 : ℝ) ^ i) atTop (𝓝 0)) :
    G 0 ≤ M := by
  have h : ∀ i : ℕ, (4 : ℝ) ^ i * (G 0 - M) ≤ G i - M := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      linarith only [hstep i, show (4 : ℝ) ^ i * 4 * (G 0 - M) ≤ 4 * (G i - M) by
        calc _ = 4 * ((4 : ℝ) ^ i * (G 0 - M)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ih (by norm_num)]
  have hb : ∀ i : ℕ, G 0 - M ≤ G i / (4 : ℝ) ^ i := by
    intro i
    apply (le_div_iff₀ (by positivity)).2
    linarith only [h i, hM]
  have := ge_of_tendsto hlim (Eventually.of_forall hb)
  linarith

/-- Every integer above a positive starting width lies in a dyadic window. -/
theorem exists_dyadic_window (b w : ℕ) (hb : 0 < b) (hw : b ≤ w) :
    ∃ j : ℕ, 2 ^ j * b ≤ w ∧ w ≤ 2 * (2 ^ j * b) := by
  have hpow : Tendsto (fun j : ℕ => 2 ^ j * b) atTop atTop := by
    apply tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ hb)
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  have hex : ∃ j : ℕ, w < 2 ^ j * b := by
    obtain ⟨j, hj⟩ := eventually_atTop.1 (hpow.eventually_gt_atTop w)
    exact ⟨j, hj j le_rfl⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h
    change w < 2 ^ k * b at hk
    rw [h, pow_zero, one_mul] at hk
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨j, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by change j < k; omega))
  · change w < 2 ^ k * b at hk
    rw [hj, pow_succ, mul_right_comm, mul_comm (2 ^ j * b) 2] at hk
    omega

end SigmaModel.CountDoublingTools
