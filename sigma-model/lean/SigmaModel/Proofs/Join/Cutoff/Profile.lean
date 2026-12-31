module

public import SigmaModel.Statements.Join.Cutoff

/-! Scalar logarithmic taper for JoinLogCutoff, L1 (P2:L4167–4169 replaced). -/

public section

namespace SigmaModel.JoinCutoff

noncomputable section

/-- Radial form of the two logarithmic arms. -/
@[expose] def profile (a r n : ℕ) : ℝ :=
  max 0 (1 - |Real.log ((max n 1 : ℕ) : ℝ) - Real.log r| / Real.log ((r : ℝ) / a))

theorem log_ratio_pos {a r : ℕ} (ha : 2 ≤ a) (har : a < r) :
    0 < Real.log ((r : ℝ) / a) :=
  Real.log_pos ((one_lt_div (by positivity : (0 : ℝ) < a)).mpr (by exact_mod_cast har))

private theorem log_radius_mono : Monotone (fun n : ℕ => Real.log ((max n 1 : ℕ) : ℝ)) := by
  intro m n h
  apply Real.log_le_log (by positivity)
  exact_mod_cast (max_le_max_right 1 h)

theorem profile_range {a r : ℕ} (ha : 2 ≤ a) (har : a < r) (n : ℕ) :
    profile a r n ∈ Set.Icc 0 1 := by
  have h := log_ratio_pos ha har
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) h.le))⟩

theorem profile_inner_zero {a r n : ℕ} (ha : 2 ≤ a) (har : a < r) (hn : n ≤ a) :
    profile a r n = 0 := by
  have ha' : (0 : ℝ) < a := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hl := log_ratio_pos ha har
  have hm := log_radius_mono hn
  dsimp only at hm
  rw [max_eq_left (by omega : 1 ≤ a)] at hm
  have hle : Real.log ((max n 1 : ℕ) : ℝ) ≤ Real.log r := hm.trans
    (Real.log_le_log ha' (by exact_mod_cast har.le))
  unfold profile
  rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left]
  rw [sub_nonpos, one_le_div hl, Real.log_div hr'.ne' ha'.ne']
  linarith

theorem profile_ring {a r : ℕ} (ha : 2 ≤ a) (har : a < r) :
    profile a r r = 1 := by
  simp [profile, max_eq_left (by omega : 1 ≤ r)]

theorem profile_outer_zero {a r n : ℕ} (ha : 2 ≤ a) (har : a < r)
    (hn : r * r ≤ n) : profile a r n = 0 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ha' : (0 : ℝ) < a := by positivity
  have hl := log_ratio_pos ha har
  have hnr : r ≤ n := by nlinarith
  have h1 : Real.log (r : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hr (by exact_mod_cast hnr)
  have h2 : Real.log ((r : ℝ) ^ 2) ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show r ^ 2 ≤ n by simpa [pow_two] using hn)
  rw [Real.log_pow] at h2
  have h3 : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  unfold profile
  rw [max_eq_left (by omega : 1 ≤ n), abs_of_nonneg (sub_nonneg.mpr h1), max_eq_left]
  rw [sub_nonpos, one_le_div hl, Real.log_div hr.ne' ha'.ne']
  push_cast at h2
  linarith

theorem cutoff_eq_profile {p a r : ℕ} (ha : 2 ≤ a) (har : a < r) (o x : Site p p) :
    joinCutoff o a r x = profile a r (joinRadius o x) := by
  have hp := log_ratio_pos ha har
  have ha' : (0 : ℝ) < a := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold joinCutoff
  dsimp only
  split_ifs with h₁ h₂
  · exact (profile_inner_zero ha har h₁).symm
  · have hn : (0 : ℝ) < joinRadius o x := by exact_mod_cast (show 0 < joinRadius o x by omega)
    have hm : Real.log (joinRadius o x : ℝ) ≤ Real.log r :=
      Real.log_le_log hn (by exact_mod_cast h₂)
    have hlog : 0 ≤ Real.log ((joinRadius o x : ℝ) / a) :=
      Real.log_nonneg ((one_le_div ha').mpr (by exact_mod_cast (show a ≤ joinRadius o x by omega)))
    unfold profile
    rw [max_eq_left (by omega : 1 ≤ joinRadius o x), abs_of_nonpos (sub_nonpos.mpr hm)]
    have he : 1 - -(Real.log (joinRadius o x : ℝ) - Real.log r) /
        Real.log ((r : ℝ) / a) = Real.log ((joinRadius o x : ℝ) / a) /
        Real.log ((r : ℝ) / a) := by
      apply (eq_div_iff hp.ne').mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne', Real.log_div hn.ne' ha'.ne',
        Real.log_div hr'.ne' ha'.ne']
      ring
    rw [he, max_eq_right (div_nonneg hlog hp.le)]
  · have hn : (0 : ℝ) < joinRadius o x := by exact_mod_cast (show 0 < joinRadius o x by omega)
    have hm : Real.log (r : ℝ) ≤ Real.log (joinRadius o x : ℝ) :=
      Real.log_le_log hr' (by exact_mod_cast (show r ≤ joinRadius o x by omega))
    unfold profile
    rw [max_eq_left (by omega : 1 ≤ joinRadius o x), abs_of_nonneg (sub_nonneg.mpr hm)]
    congr 1
    symm
    apply (eq_div_iff hp.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne', Real.log_div (by positivity : (r:ℝ)^2 ≠ 0)
      (mul_ne_zero ha'.ne' hn.ne'), Real.log_mul ha'.ne' hn.ne', Real.log_pow,
      Real.log_div hr'.ne' ha'.ne']
    ring

theorem profile_mono {a r : ℕ} (ha : 2 ≤ a) (har : a < r) {n : ℕ} (hn : n < r) :
    profile a r n ≤ profile a r (n + 1) := by
  have hp := log_ratio_pos ha har
  have h := log_radius_mono (show n ≤ n + 1 by omega)
  have h' := log_radius_mono (show n + 1 ≤ r by omega)
  dsimp only at h h'
  rw [max_eq_left (by omega : 1 ≤ r)] at h'
  unfold profile
  rw [abs_of_nonpos (sub_nonpos.mpr h'), abs_of_nonpos (sub_nonpos.mpr (h.trans h'))]
  apply max_le_max_left
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ hp.le
  linarith

theorem profile_antitone {a r : ℕ} (ha : 2 ≤ a) (har : a < r) {n : ℕ} (hn : r ≤ n) :
    profile a r (n + 1) ≤ profile a r n := by
  have hp := log_ratio_pos ha har
  have h := log_radius_mono (show n ≤ n + 1 by omega)
  have h' := log_radius_mono hn
  dsimp only at h h'
  rw [max_eq_left (by omega : 1 ≤ r)] at h'
  unfold profile
  rw [abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg (sub_nonneg.mpr (h'.trans h))]
  apply max_le_max_left
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ hp.le
  linarith

/-- The adjacent radial increment is bounded by twice the reciprocal outer radius. -/
theorem profile_increment {a r : ℕ} (ha : 2 ≤ a) (har : a < r) (n : ℕ) :
    ((n : ℝ) + 1) * |profile a r (n + 1) - profile a r n| ≤
      2 / Real.log ((r : ℝ) / a) := by
  have hp := log_ratio_pos ha har
  by_cases hz : n = 0
  · subst n
    simp [profile_inner_zero ha har (show 0 ≤ a by omega),
      profile_inner_zero ha har (show 1 ≤ a by omega)]
    positivity
  have hn : 1 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div (by positivity) hn'.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1) hn')
    convert h using 1
    field_simp
    ring
  have hm := Real.log_le_log hn' (show (n : ℝ) ≤ n + 1 by linarith)
  have hl : |profile a r (n + 1) - profile a r n| ≤
      (Real.log ((n : ℝ) + 1) - Real.log n) / Real.log ((r : ℝ) / a) := by
    unfold profile
    rw [max_eq_left (by omega : 1 ≤ n), max_eq_left (by omega : 1 ≤ n + 1), Nat.cast_add,
      Nat.cast_one]
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left,
      ← sub_div, abs_div, abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [abs_sub_comm]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      rw [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hm)])
  calc
    _ ≤ ((n : ℝ) + 1) * ((1 / (n : ℝ)) / Real.log ((r : ℝ) / a)) :=
      mul_le_mul_of_nonneg_left (hl.trans (div_le_div_of_nonneg_right hlog hp.le)) (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ hp).mpr
      rw [mul_assoc, div_mul_cancel₀ _ hp.ne']
      rw [mul_one_div]
      apply (div_le_iff₀ hn').mpr
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith

end
end SigmaModel.JoinCutoff

