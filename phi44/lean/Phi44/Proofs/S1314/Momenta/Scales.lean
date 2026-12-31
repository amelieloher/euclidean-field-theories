module

public import Phi44.Statements.S1314.Mobility
import Mathlib.Algebra.Order.Floor.Semiring

/-! Scale selection and accumulation for Lemma 13.9, lines 4743 and 4753–4755. -/

open Filter

namespace Phi44.Proofs.SmallMomentumAux

/-- A logarithmic number of levels suffices to shorten the length by a factor x. -/
public theorem exists_scale_count {b u : ℝ} (hb : 1 < b) :
    ∃ X ≥ (4 : ℝ), ∀ x ≥ X, ∀ z ≤ u / x, 0 < z →
      ∃ k : ℕ, x ≤ b ^ k ∧ (k : ℝ) ≤ x / 2 ∧
        (k : ℝ) + 1 ≤ (2 + (1 + |Real.log u|) / Real.log b) * (1 + |Real.log z|) := by
  have hb₀ : 0 < Real.log b := Real.log_pos hb
  obtain ⟨X, hX⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound (show 0 < Real.log b / 4 by positivity))
  refine ⟨max X 4, le_max_right _ _, ?_⟩
  intro x hx z hz hz₀
  have hx₄ := (le_max_right X 4).trans hx
  have hx₀ : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hc' : Real.log x ≤ Real.log b / 4 * x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_pos hx₀, id_eq] using hX x ((le_max_left X 4).trans hx)
  let k := ⌈Real.log x / Real.log b⌉₊
  have hk : Real.log x / Real.log b ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) < Real.log x / Real.log b + 1 := Nat.ceil_lt_add_one (div_nonneg hlog hb₀.le)
  have hkx : Real.log x / Real.log b ≤ x / 4 := (div_le_iff₀ hb₀).mpr (by linarith only [hc'])
  refine ⟨k, ?_, by linarith only [hk', hkx, hx₄], ?_⟩
  · apply (Real.log_le_log_iff hx₀ (pow_pos (zero_lt_one.trans hb) _)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hb₀).mp hk
  · have hzx : z * x ≤ u := (le_div_iff₀ hx₀).mp hz
    have hzlog := Real.log_le_log (mul_pos hz₀ hx₀) hzx
    rw [Real.log_mul hz₀.ne' hx₀.ne'] at hzlog
    have habsz := neg_le_abs (Real.log z)
    have habsu := le_abs_self (Real.log u)
    have hlog' : Real.log x ≤ (1 + |Real.log u|) * (1 + |Real.log z|) := by
      nlinarith only [hzlog, habsz, habsu, abs_nonneg (Real.log u), abs_nonneg (Real.log z)]
    have hdiv : Real.log x / Real.log b ≤
        (1 + |Real.log u|) / Real.log b * (1 + |Real.log z|) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hlog' hb₀.le
    nlinarith only [hk', hdiv, abs_nonneg (Real.log z)]

/-- Telescoping the finite-increment bound across the scale bands. -/
public theorem band_increment {b K : ℝ} (hb : 1 < b)
    {f : ℝ → ℝ} {n m : ℕ} (hnm : n ≤ m) {R : ℝ} (hR : R ∈ Set.Icc (b ^ m) (b ^ (m + 1)))
    (hstep : ∀ j ∈ Set.Icc n m, ∀ r ∈ Set.Icc (b ^ j) (b ^ (j + 1)),
      0 ≤ f r - f (b ^ j) ∧ f r - f (b ^ j) ≤ K) :
    0 ≤ f R - f (b ^ n) ∧ f R - f (b ^ n) ≤ ((m - n : ℕ) + 1 : ℝ) * K := by
  have htel (j : ℕ) (hnj : n ≤ j) (hjm : j ≤ m) :
      0 ≤ f (b ^ j) - f (b ^ n) ∧ f (b ^ j) - f (b ^ n) ≤ ((j - n : ℕ) : ℝ) * K := by
    induction j, hnj using Nat.le_induction with
    | base => simp
    | succ j hnj ih =>
      have hjm' : j ≤ m := by omega
      obtain ⟨hl, hu⟩ := ih hjm'
      obtain ⟨h0, h1⟩ := hstep j ⟨hnj, hjm'⟩ (b ^ (j + 1))
        ⟨pow_le_pow_right₀ hb.le (Nat.le_succ j), le_rfl⟩
      have hs : j + 1 - n = j - n + 1 := by omega
      rw [hs, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact ⟨by linarith only [hl, h0], by linarith only [hu, h1]⟩
  obtain ⟨hl, hu⟩ := htel m hnm le_rfl
  obtain ⟨h0, h1⟩ := hstep m ⟨hnm, le_rfl⟩ R hR
  rw [add_mul, one_mul]
  exact ⟨by linarith only [hl, h0], by linarith only [hu, h1]⟩

end Phi44.Proofs.SmallMomentumAux
