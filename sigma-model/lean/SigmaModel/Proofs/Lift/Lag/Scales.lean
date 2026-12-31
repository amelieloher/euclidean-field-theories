module

public import SigmaModel.Proofs.Lift.Chords.Scales
public import SigmaModel.Proofs.Loc.Near.Scales

/-! Uniform scalar bounds for the short interval and the rare-event term, L4268–L4281. -/

public section

open Filter

namespace SigmaModel.LiftLag

/-- The lag length is bounded by a constant times log b. -/
theorem lag_length_le {C b : ℝ} (hC : 0 ≤ C) (hb : 1 ≤ Real.log b) :
    ((2 + locLag (2*C) b : ℕ) : ℝ) ≤ (3 + 2*C) * Real.log b := by
  have hlog := Real.log_le_self (by linarith : 0 ≤ Real.log b)
  have hl := Real.log_nonneg hb
  have hc := Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ 2*C) hl)
  unfold locLag
  push_cast
  nlinarith only [hc, mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ 2*C), hb]

/-- Thresholds needed for lagged strengths and for the negligible exponential error. -/
theorem lag_scales {C M c Cpre : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : 0 < c) :
    ∃ b₀ : ℝ, Real.exp 2 ≤ b₀ ∧
      ∀ b ≥ b₀,
        M * ((2 + locLag (2*C) b : ℕ) : ℝ) ≤ b / 2 ∧
        ((2 + locLag (2*C) b : ℕ) : ℝ) * Real.log b ^ 4 ≤ b ∧
        Real.exp (-c * Real.log b ^ 5 + Cpre * (3 * Real.log b) ^ 3) ≤ 1 := by
  let K := 3 + 2*C
  have hK : 0 < K := by dsimp [K]; linarith
  have h₁ := LocNear.log_bounded_by_strength 1
    (show 0 < (1 : ℝ) / (2 * (1+M) * K) by positivity)
  have h₂ := LocNear.log_bounded_by_strength 5 (inv_pos.mpr hK)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (h₁.and h₂)
  let R := max 2 (27*Cpre/c)
  let b₁ := max b₀ (Real.exp R)
  have hR : 2 ≤ R := le_max_left _ _
  refine ⟨b₁, (Real.exp_le_exp.mpr hR).trans (le_max_right ..), ?_⟩
  intro b hb
  have hbexp := (le_max_right b₀ (Real.exp R)).trans hb
  have hbpos := (Real.exp_pos _).trans_le hbexp
  have hlog := (Real.le_log_iff_exp_le hbpos).2 hbexp
  have hlog₁ : 1 ≤ Real.log b := by linarith
  have hlen := lag_length_le hC hlog₁
  have hlen' : ((2 + locLag (2*C) b : ℕ) : ℝ) ≤ K * Real.log b := hlen
  obtain ⟨h₁, h₂⟩ := hb₀ b ((le_max_left ..).trans hb)
  refine ⟨?_, ?_, ?_⟩
  · have h₁' : Real.log b ≤ b / (2 * (1+M) * K) := by
      simpa [div_eq_mul_inv, mul_comm] using h₁
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(1+M)*K)).mp h₁'
    have hn := mul_le_mul_of_nonneg_left hlen' hM
    nlinarith only [hh, hn, mul_nonneg hK.le (by linarith : 0 ≤ Real.log b)]
  · calc
      _ ≤ K * Real.log b * Real.log b ^ 4 := mul_le_mul_of_nonneg_right hlen' (by positivity)
      _ = K * Real.log b ^ 5 := by ring
      _ ≤ b := by
        have := mul_le_mul_of_nonneg_left h₂ hK.le
        rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at this
  · rw [Real.exp_le_one_iff]
    have hRa : 27*Cpre/c ≤ Real.log b := (le_max_right ..).trans hlog
    have hca := (div_le_iff₀ hc).mp hRa
    have hs : Real.log b ≤ Real.log b ^ 2 := by nlinarith
    have hcc := mul_le_mul_of_nonneg_right (hca.trans
      (mul_le_mul_of_nonneg_right hs hc.le)) (by positivity : 0 ≤ Real.log b ^ 3)
    nlinarith only [hcc]

/-- A uniform adjacent increment bound controls all strengths in a short interval. -/
theorem strength_window {b : ℕ → ℝ} {M : ℝ} {i l : ℕ}
    (hM : 0 ≤ M) (h : ∀ j, i ≤ j → j < l → |b (j+1) - b j| ≤ M)
    (hbudget : M * (l-i : ℕ) ≤ b i / 2) :
    ∀ j, i ≤ j → j ≤ l → b i / 2 ≤ b j ∧ b j ≤ 2 * b i := by
  have hdiff (m : ℕ) (hm : i+m ≤ l) : |b (i+m) - b i| ≤ M * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := h (i+m) (by omega) (by omega)
      have hh := abs_add_le (b (i+m+1) - b (i+m)) (b (i+m) - b i)
      rw [sub_add_sub_cancel] at hh
      rw [Nat.cast_succ, mul_add, mul_one]
      have h' := add_le_add hstep (ih (by omega))
      exact hh.trans (by simpa only [add_comm M (M * (m : ℝ))] using h')
  intro j hij hj
  have he : i + (j-i) = j := by omega
  have hj' := hdiff (j-i) (by omega)
  rw [he] at hj'
  have hle := mul_le_mul_of_nonneg_left
    (show ((j-i : ℕ) : ℝ) ≤ (l-i : ℕ) by exact_mod_cast Nat.sub_le_sub_right hj i) hM
  obtain ⟨ha,hb⟩ := abs_le.mp (hj'.trans (hle.trans hbudget))
  have hbpos : 0 ≤ b i := by
    linarith [mul_nonneg hM (Nat.cast_nonneg (α := ℝ) (l-i))]
  constructor <;> linarith

end SigmaModel.LiftLag
