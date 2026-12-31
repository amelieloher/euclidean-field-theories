module

public import SigmaModel.Defs.Point.Correlation
public import SigmaModel.Proofs.Loc.PressureNodes.Depth

/-! Running-length and stiffness comparisons for l.point.early, L7744–L7785. -/

public section

namespace SigmaModel.PointEarlyTools

theorem shorter_remaining {n : ℕ} (hn : 3 ≤ n) {β u r B : ℝ}
    (h : IsRemaining n β r B) (hu : 1 ≤ u) (hur : u ≤ r) :
    ∃ b, IsRemaining n β u b ∧ B ≤ b := by
  have hlog := Real.log_le_log (zero_lt_one.trans_le hu) hur
  have hmin := (logLength_strictMonoOn hn).monotoneOn
    (show (2 * Real.pi)⁻¹ ∈ Set.Ici (2 * Real.pi)⁻¹ from le_rfl) h.2.2.1 h.2.2.1
  obtain ⟨b, hb⟩ := exists_isRemaining hn hu h.2.1 (by linarith [h.2.2.2])
  refine ⟨b, hb, ?_⟩
  exact (logLength_strictMonoOn hn).le_iff_le h.2.2.1 hb.2.2.1 |>.mp
    (by linarith [h.2.2.2, hb.2.2.2])

theorem exponent_sub_one_nonneg {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l) :
    0 ≤ harmonicExponent n l - 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  unfold harmonicExponent
  rw [sub_nonneg, le_div_iff₀ (show 0 < (n : ℝ) - 2 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ (l : ℝ) + n - 2 by linarith)]

theorem gradientScale_sq (n l : ℕ) {β r B : ℝ} (hβ : 0 < β) (hB : 0 < B) :
    pointGradientScale n l β r B ^ 2 =
      (B / β) ^ (harmonicExponent n l - 1) / r ^ 2 := by
  rw [pointGradientScale, div_pow, ← Real.rpow_mul_natCast (div_nonneg hB.le hβ.le)]
  congr 2
  ring

/-- Comparison on any shorter length, using a polynomial in the length ratio. -/
theorem gradientScale_compare {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    {β u r b B : ℝ} (h : IsRemaining n β r B) (hb : IsRemaining n β u b)
    (hB : 1 ≤ B) (hur : u ≤ r) :
    pointGradientScale n l β u b ^ 2 ≤
      (n : ℝ) ^ (harmonicExponent n l - 1) *
        (r / u) ^ (harmonicExponent n l + 1) * pointGradientScale n l β r B ^ 2 := by
  have hu : 0 < u := zero_lt_one.trans_le hb.1
  have hr : 0 < r := hu.trans_le hur
  have hβ : 0 < β := (zero_lt_one.trans_le hB).trans_le (h.le hn)
  obtain ⟨hBb, hdiff⟩ := LocPressureNodes.remaining_change hn h hb hB hur
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hbp : 0 < b := hBp.trans_le hBb
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ r / u := (le_div_iff₀ hu).2 (by simpa using hur)
  have htpos : 0 < r / u := by positivity
  have hlog := Real.log_le_sub_one_of_pos htpos
  have hratio : b / B ≤ (n : ℝ) * (r / u) := by
    rw [div_le_iff₀ hBp]
    have h₁ : b - B ≤ ((n : ℝ) - 2) * (r / u - 1) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hlog (by linarith))
    have h₃ : B + ((n : ℝ) - 2) * (r / u - 1) ≤
        (n : ℝ) * (r / u) * B := by
      have := mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ (n : ℝ) * (r / u) - 1 by
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) (sub_nonneg.mpr ht)])
      nlinarith
    linarith
  let p := harmonicExponent n l - 1
  have hp : 0 ≤ p := exponent_sub_one_nonneg hn hl
  have hpw : (b / B) ^ p ≤ ((n : ℝ) * (r / u)) ^ p :=
    Real.rpow_le_rpow (by positivity) hratio hp
  rw [Real.mul_rpow (by positivity : 0 ≤ (n : ℝ)) htpos.le] at hpw
  rw [gradientScale_sq n l hβ hbp, gradientScale_sq n l hβ hBp]
  rw [show harmonicExponent n l + 1 = p + 2 by dsimp [p]; ring]
  change (b / β) ^ p / u ^ 2 ≤ (n : ℝ) ^ p * (r / u) ^ (p + 2) *
    ((B / β) ^ p / r ^ 2)
  have he : b / β = (b / B) * (B / β) := by field_simp
  rw [he, Real.mul_rpow (by positivity : 0 ≤ b / B) (by positivity : 0 ≤ B / β),
    Real.rpow_add htpos, Real.rpow_two]
  calc
    (b / B) ^ p * (B / β) ^ p / u ^ 2 ≤
        ((n : ℝ) ^ p * (r / u) ^ p) * (B / β) ^ p / u ^ 2 := by
      gcongr
    _ = _ := by field_simp

theorem pointLength_mono {β s t : ℝ} (hβ : 0 ≤ β) (hst : s ≤ t) :
    pointLength β s ≤ pointLength β t :=
  max_le_max le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hst hβ))

theorem pointLength_half {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    pointLength β s ≤ 2 * pointLength β (s / 2) := by
  have h : 0 ≤ β * (s / 2) := by positivity
  have hsqrt : Real.sqrt (β * s) ≤ 2 * Real.sqrt (β * (s / 2)) := by
    have h₁ := Real.sq_sqrt h
    have h₂ := Real.sq_sqrt (mul_nonneg hβ hs)
    nlinarith [Real.sqrt_nonneg (β * s), Real.sqrt_nonneg (β * (s / 2))]
  unfold pointLength
  exact max_le (by linarith [le_max_left (1 : ℝ) (Real.sqrt (β * (s / 2)))])
    (hsqrt.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))

theorem pointLength_le {β r t : ℝ} (hβ : 0 < β) (hr : 1 ≤ r)
    (ht : t ≤ pointTime β r) : pointLength β t ≤ r := by
  unfold pointLength
  refine max_le hr ?_
  apply (Real.sqrt_le_iff).2 ⟨by linarith, ?_⟩
  unfold pointTime at ht
  simpa only [mul_comm] using (le_div_iff₀ hβ).mp ht

end SigmaModel.PointEarlyTools
