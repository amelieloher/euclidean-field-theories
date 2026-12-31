module

public import SigmaModel.Proofs.Lift.OffsetFar.History
public import SigmaModel.Proofs.Lift.OffsetFar.Component
public import SigmaModel.Proofs.Loc.Score.Scales

/-! LiftOffsetFar. Scale comparisons for the far derivative bound in L4106–L4109. -/

public section

namespace SigmaModel.LiftOffsetFar

open Classical MeasureTheory Tools
open scoped ENNReal

noncomputable section

theorem log_small (h : ℕ) : ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀,
    16 * ((h + 1 : ℕ) : ℝ) * Real.log b ^ 18 ≤ b := by
  have hε : 0 < (1 : ℝ) / (16 * ((h + 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.mp
    (LocScore.logPower_eventually_le 18 (a := 1) (by norm_num) hε)
  refine ⟨max 2 b₀, by linarith [le_max_left (2 : ℝ) b₀], ?_⟩
  intro b hb
  have H := hb₀ b ((le_max_right ..).trans hb)
  rw [show (18 : ℝ) = (18 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one] at H
  exact (le_div_iff₀' (by positivity : 0 < 16 * ((h + 1 : ℕ) : ℝ))).mp
    (by simpa [div_eq_mul_inv, mul_comm] using H)

theorem separated_scale (D : ℕ) {b b' R L c : ℝ} (hb : 1 ≤ b) (hb' : 0 < b')
    (hbcomp : b' ≤ 2 * b) (hL : 0 < L) (hc : 0 < c)
    (hlarge : 2 * L * 2 ^ (D + 1) ≤ b) (hR : b ^ (D + 3) < R)
    (l : ℕ) (hl : R / 2 ≤ L * l) :
    b' ^ (D + 1) ≤ (l : ℝ) ∧
      -c * l / b' ^ D ≤ -(c / (2 * L * 2 ^ D)) * R / b ^ D := by
  have hbpos : 0 < b := by linarith
  have hRpos : 0 < R := (pow_pos hbpos _).trans hR
  have hll : R ≤ (2 * L) * l := by linarith
  have hpow : b' ^ (D + 1) ≤ (2 * b) ^ (D + 1) :=
    pow_le_pow_left₀ hb'.le hbcomp _
  have hbpow : (2 * L) * (2 * b) ^ (D + 1) ≤ b ^ (D + 3) := by
    have hbsq : b ≤ b ^ 2 := by nlinarith
    calc
      _ = (2 * L * 2 ^ (D + 1)) * b ^ (D + 1) := by rw [mul_pow]; ring
      _ ≤ b ^ 2 * b ^ (D + 1) :=
        mul_le_mul_of_nonneg_right (hlarge.trans hbsq) (pow_nonneg hbpos.le _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  refine ⟨?_, ?_⟩
  · apply (le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * L))
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      (hbpow.trans (hR.le.trans hll))
  · have hbpow' : b' ^ D ≤ 2 ^ D * b ^ D := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hb'.le hbcomp _
    have hcl : R / (2 * L) ≤ l := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hA : c * (R / (2 * L)) / (2 ^ D * b ^ D) ≤ c * l / b' ^ D := by
      apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hbpow'
    have he : c * (R / (2 * L)) / (2 ^ D * b ^ D) =
        c / (2 * L * 2 ^ D) * R / b ^ D := by ring
    rw [he] at hA
    convert neg_le_neg hA using 1 <;> ring

/-- The support and derivative power estimates give a single polynomial factor. -/
theorem growth_cost (h E : ℕ) {b N P C : ℝ} (hb : 1 ≤ b)
    (_hN : 0 < N) (hP : 0 < P) (hC : 0 < C) (k : ℕ)
    (hk : (k : ℝ) ≤ N * b ^ 36) (c R : ℝ) (D : ℕ) :
    ((k * (h + 2) : ℕ) : ℝ≥0∞) ^ (h + 1) *
      ENNReal.ofReal ((P * b ^ E) ^ (h + 1)) *
      (ENNReal.ofReal (C * Real.exp (-c * R / b ^ D)) +
        ENNReal.ofReal (C * Real.exp (-c * R / b ^ D))) ≤
      ENNReal.ofReal (((N * (h + 2) * P) ^ (h + 1) * (2 * C)) *
        b ^ ((36 + E) * (h + 1)) * Real.exp (-c * R / b ^ D)) := by
  have hpos : 0 ≤ b := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  calc
    _ ≤ ((N * b ^ 36) * ((h : ℝ) + 2)) ^ (h + 1) *
        (P * b ^ E) ^ (h + 1) *
        (C * Real.exp (-c * R / b ^ D) + C * Real.exp (-c * R / b ^ D)) := by
      gcongr
    _ = _ := by
      rw [← mul_pow, show (N * b ^ 36 * ((h : ℝ) + 2)) * (P * b ^ E) =
        (N * ((h : ℝ) + 2) * P) * b ^ (36 + E) by rw [pow_add]; ring, mul_pow, ← pow_mul]
      ring

end
end SigmaModel.LiftOffsetFar
