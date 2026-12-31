module

public import SigmaModel.Statements.FieldLimit.Scale
public import SigmaModel.Proofs.Point.Square.Square
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Mass.LocalPeriod.Dyadic
public import SigmaModel.Proofs.Cost.LabelOne.Scales
public import SigmaModel.Proofs.Mob.TrialGradient.Scales

/-! Scale and period bounds for FieldSplit (L7908–L7927). -/

public section

namespace SigmaModel.FieldSplit

open Real

theorem grid_level_le {n L j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H β b : ℝ} (hH : 2 ≤ H) (hb : H ≤ b)
    (hrem : IsRemaining n β ((L : ℝ)^j) b) :
    j ≤ gridTop n L H β := by
  have hbranch : (2 * π)⁻¹ ≤ H := by
    have := inv_le_one_of_one_le₀ (show 1 ≤ 2 * π by linarith [pi_gt_three])
    linarith
  have hΦ := (logLength_strictMonoOn hn).monotoneOn hbranch hrem.2.2.1 hb
  unfold gridTop
  apply Nat.le_floor
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < L by omega)))).2
  rw [← log_pow]
  linarith [hrem.2.2.2]

theorem period_window {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hdy : IsDyadic L)
    {H a Pper : ℝ} (hH : 2 ≤ H) (ha : 0 < a) (hPper : 1 ≤ Pper) :
    ∃ M : ℝ, H ≤ M ∧ ∀ {β r B : ℝ} {R k : ℕ},
      M ≤ B → IsRemaining n β r B → 3 ≤ R → a * rBeta n β ≤ R →
      (L : ℝ)^k ≤ r →
      ∀ S : ℕ → ℝ, (∀ j ≤ k, IsRemaining n β ((L : ℝ)^j) (S j)) →
      ∃ P : ℕ, 3 ≤ P ∧ IsDyadic P ∧ (R : ℝ) / sqrt 2 ≤ P ∧
        (P : ℝ) ≤ sqrt 2 * R ∧
        ∀ j ≤ k, M ≤ S j ∧ 4 * L ^ j ≤ R ∧
          MobRectWindow L (gridTop n L H β) j P P (S j) Pper := by
  obtain ⟨M₀, hM₀, point⟩ := PointSquare.proof n L hn hL H a Pper hH ha (by linarith)
  let M := max H M₀
  refine ⟨M, le_max_left .., ?_⟩
  intro β r B R k hB hrem hR hRa hk S hS
  obtain ⟨P, hP, hPd, hlo, hhi⟩ := MassLocalPeriod.nearby_dyadic hR
  refine ⟨P, hP, hPd, hlo, hhi, ?_⟩
  intro j hj
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hSr : B ≤ S j :=
    CostLabelOne.remaining_le hn (hS j hj) hrem ((pow_le_pow_right₀ hLr hj).trans hk)
  have hSj : M ≤ S j := hB.trans hSr
  have hHj : H ≤ S j := (le_max_left ..).trans hSj
  have hβ : H ≤ β := hHj.trans ((hS j hj).le hn)
  have hjN := grid_level_le hn hL hH hHj (hS j hj)
  obtain ⟨hJj, hJN, hmar, hsize, -⟩ :=
    point β hβ j hjN (S j) (hS j hj) ((le_max_right ..).trans hSj)
  let J := pointTop L j Pper (S j)
  change j < J at hJj
  change J ≤ gridTop n L H β at hJN
  change (L : ℝ)^j * S j ^ (Pper + 2) ≤ (L : ℝ)^J at hmar
  change (L : ℝ)^J ≤ a * rBeta n β / 16 at hsize
  have hsize' : (L : ℝ)^J ≤ R / 16 := hsize.trans (by gcongr)
  have hsizeR : 16 * L ^ J ≤ R := by exact_mod_cast (by linarith : 16 * (L : ℝ)^J ≤ R)
  have hsizeP : 2 * L ^ J ≤ P := by
    have hs : sqrt (2 : ℝ) ≤ 2 := by
      rw [sqrt_le_iff]
      norm_num
    have hs' : 0 < sqrt (2 : ℝ) := by positivity
    have hRP : (R : ℝ) ≤ 2 * P := by
      have h := (div_le_iff₀ hs').mp hlo
      nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) P)]
    exact_mod_cast (show 2 * (L : ℝ)^J ≤ P by linarith)
  have hpow : L ^ j ≤ L ^ J := Nat.pow_le_pow_right (by omega) hJj.le
  have hJdy : IsDyadic (L ^ J) := by
    obtain ⟨d, rfl⟩ := hdy
    exact ⟨d * J, by rw [pow_mul]⟩
  have hdvd := MassLocalPeriod.dyadic_dvd hJdy hPd (by omega : L ^ J ≤ P)
  refine ⟨hSj, by omega, hjN, hP, hP, by omega, by omega, J, hJj, hJN,
    hdvd, hdvd, ?_⟩
  have he : (L : ℝ)^J = (L : ℝ)^j * (L : ℝ)^(J-j) := by
    rw [← pow_add, Nat.add_sub_of_le hJj.le]
  rw [he] at hmar
  have hlarge : 1 ≤ S j := by linarith
  refine (rpow_le_rpow_of_exponent_le hlarge (by linarith : Pper ≤ Pper + 2)).trans ?_
  exact le_of_mul_le_mul_left hmar (by positivity)

/-- Once the remaining stiffness is large, rounding to the selected grid costs
at most a factor two in stiffness, also at every later level below r. -/
theorem rounded_strength {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {β r B b : ℝ} {k : ℕ}, T ≤ B →
      IsRemaining n β r B → IsRemaining n β ((L : ℝ)^k) b →
      fieldLevel L r B ≤ k → b ≤ 2 * B := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hl : 0 < log L := log_pos (by exact_mod_cast (show 1 < L by omega))
  let d := (n : ℝ) - 2
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (LocScore.logPower_eventually_le 1 (a := 1) (ε := d⁻¹)
      one_pos (inv_pos.mpr hd))
  let M := max 1 (max T (d * log L + log 2 + 1))
  refine ⟨M, le_max_left .., ?_⟩
  intro β r B b k hB hrem hb hk
  have hB1 : 1 ≤ B := (le_max_left ..).trans hB
  have hBp : 0 < B := by linarith
  have hr : 0 < r := by linarith [hrem.1]
  have hm : 0 < fieldMin r B := by unfold fieldMin; positivity
  have hmin : fieldMin r B ≤ r := min_le_left _ _
  have hfloor := Nat.lt_floor_add_one (a := log (r / fieldMin r B) / log L)
  have hfloor' : log (r / fieldMin r B) < (k + 1 : ℝ) * log L := by
    have hk' : (fieldLevel L r B : ℝ) ≤ k := by exact_mod_cast hk
    unfold fieldLevel at hk'
    apply (div_lt_iff₀ hl).mp
    exact hfloor.trans_le (by linarith)
  rw [log_div hr.ne' hm.ne'] at hfloor'
  have hlogmin : log (fieldMin r B) ≤ log B / 6 := by
    calc
      _ ≤ log (B ^ (1 / 6 : ℝ)) := log_le_log hm (min_le_right _ _)
      _ = _ := by rw [log_rpow hBp]; ring
  have hlogT := hT B ((le_max_left T _).trans ((le_max_right 1 _).trans hB))
  rw [rpow_one, rpow_one, ← div_eq_inv_mul] at hlogT
  have hlog := (le_div_iff₀ hd).mp hlogT
  have hlinear : d * log L + log 2 + 1 ≤ B :=
    (le_max_right T _).trans ((le_max_right 1 _).trans hB)
  have hdiff : logLength n b - logLength n B = log r - (k : ℝ) * log L := by
    rw [hb.2.2.2, hrem.2.2.2, log_pow]
    ring
  have hbranch : (2 * π)⁻¹ ≤ 2 * B := by
    have := inv_le_one_of_one_le₀ (show 1 ≤ 2 * π by linarith [pi_gt_three])
    linarith
  apply (logLength_strictMonoOn hn).le_iff_le hb.2.2.1 hbranch |>.mp
  have hbig : logLength n (2 * B) - logLength n B =
      (2 * π * B - log 2) / d := by
    unfold logLength d
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hBp.ne']
    ring
  rw [← sub_le_sub_iff_right (logLength n B), hdiff, hbig]
  apply (le_div_iff₀ hd).2
  have htemp : log r - (k : ℝ) * log L ≤ log L + log B / 6 := by
    linarith only [hfloor', hlogmin]
  have htemp' := mul_le_mul_of_nonneg_right htemp hd.le
  dsimp [d] at hlog hlinear htemp' ⊢
  nlinarith [pi_gt_three, mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three]) hBp.le]

/-- The coefficient of L7914 in the field normalization. -/
theorem amplitude_coefficient {n : ℕ} (hn : 3 ≤ n) {β b B : ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hB : 0 < B) :
    sqrt (β / mobilityScale n β B) * mobAmplitude n β b =
      sqrt b * (b / B) ^ (((n : ℝ)-2)⁻¹ / 2) := by
  have hν := (MobTrialGradientProof.amplitude_exponent hn).2.2
  have he : spinNu n 1 = 1 / 2 + ((n : ℝ)-2)⁻¹ / 2 := by linarith
  let κ := ((n : ℝ)-2)⁻¹ / 2
  change _ = sqrt b * (b / B) ^ κ
  rw [mobAmplitude, spinAmplitude, he]
  change sqrt (β / mobilityScale n β B) * (b / β) ^ (1 / 2 + κ) = _
  rw [rpow_add (div_pos hb hβ), sqrt_eq_rpow, sqrt_eq_rpow]
  rw [div_rpow hβ.le (by unfold mobilityScale; positivity), mobilityScale,
    ← rpow_mul (by positivity : 0 ≤ B / β)]
  have hκ : ((n : ℝ)-2)⁻¹ * (1 / 2) = κ := by dsimp [κ]; ring
  rw [hκ, div_rpow hb.le hβ.le, div_rpow hb.le hβ.le, div_rpow hB.le hβ.le,
    div_rpow hb.le hB.le]
  have hβκ := rpow_pos_of_pos hβ κ
  have hBκ := rpow_pos_of_pos hB κ
  have hβhalf := rpow_pos_of_pos hβ (1/2 : ℝ)
  field_simp

/-- Cancel the child chord scale against the field coefficient. -/
theorem amplitude_scaled {n : ℕ} (hn : 3 ≤ n) {β b B bk : ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hB : 0 < B) (hbk : 0 < bk) (hclose : bk ≤ 2*B) :
    (sqrt (β / mobilityScale n β B) * mobAmplitude n β b) / sqrt b ≤
      2 * (b / bk) ^ (((n : ℝ)-2)⁻¹ / 2) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let κ := ((n : ℝ)-2)⁻¹ / 2
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ₁ : κ ≤ 1 := by
    dsimp [κ]
    have h := inv_le_one_of_one_le₀ (show 1 ≤ (n : ℝ)-2 by linarith)
    linarith
  rw [amplitude_coefficient hn hβ hb hB, mul_comm (sqrt b), mul_div_assoc,
    div_self (sqrt_pos.mpr hb).ne', mul_one]
  change (b/B)^κ ≤ 2*(b/bk)^κ
  have he : b / B = b / bk * (bk / B) := by field_simp
  rw [he, mul_rpow (by positivity) (by positivity), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ (2:ℝ)^κ := rpow_le_rpow (by positivity) ((div_le_iff₀ hB).2 hclose) hκ
    _ ≤ _ := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hκ₁

end SigmaModel.FieldSplit
