import YMFlowBridge.Statements.Admissible

/-!
# Proof of T10.1

Arithmetic for the first clause. For the second, with `x = log h`, `y = log α` one has `|y - x| ≤ 2`; the three
estimates (threshold, cover size, loop cap) follow for `x ≥ 576` and `x ≥ 16 / ε`.
-/

namespace Bridge.T10_1

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

lemma log_bounds {h α : ℝ} (hh : Real.exp 576 ≤ h) (h1 : h / 4 ≤ α) (h2 : α ≤ 3 * h) :
    Real.log h - 2 ≤ Real.log α ∧ Real.log α ≤ Real.log h + 2 := by
  have hpos : 0 < h := lt_of_lt_of_le (Real.exp_pos _) hh
  have hα : 0 < α := lt_of_lt_of_le (by positivity) h1
  constructor
  · have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hpos.ne' (by norm_num)] at h3
    have h4 : Real.log 4 ≤ 2 := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  · have h3 := Real.log_le_log hα h2
    rw [Real.log_mul (by norm_num) hpos.ne'] at h3
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith

lemma sq_loglog_diff {x y : ℝ} (hx : 576 ≤ x) (h1 : x - 2 ≤ y) (h2 : y ≤ x + 2) :
    |Real.log x ^ 2 - Real.log y ^ 2| ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hs2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hs24 : 24 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  set s := Real.sqrt x with hs
  have lx : Real.log x ≤ 2 * s := log_le_two_sqrt hx0
  have lx0 : 0 < Real.log x := Real.log_pos (by linarith)
  have ly0 : 0 < Real.log y := Real.log_pos (by linarith)
  have ly : Real.log y ≤ 1 + 2 * s := by
    have h3 : Real.log y ≤ Real.log (2 * x) := Real.log_le_log hy0 (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h3
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have d1 : Real.log x - Real.log y ≤ 4 / x := by
    have e : Real.log x - Real.log y = Real.log (x / y) := (Real.log_div hx0.ne' hy0.ne').symm
    have h := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h5 : x / y - 1 ≤ 4 / x := by
      rw [div_sub_one hy0.ne', div_le_div_iff₀ hy0 hx0]
      nlinarith
    linarith
  have d2 : Real.log y - Real.log x ≤ 4 / x := by
    have e : Real.log y - Real.log x = Real.log (y / x) := (Real.log_div hy0.ne' hx0.ne').symm
    have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have h5 : y / x - 1 ≤ 4 / x := by
      rw [div_sub_one hx0.ne', div_le_div_iff₀ hx0 hx0]
      nlinarith
    linarith
  have dd : |Real.log x - Real.log y| ≤ 4 / x := abs_le.2 ⟨by linarith, d1⟩
  have dd' : |Real.log x - Real.log y| * x ≤ 4 := by
    have := mul_le_mul_of_nonneg_right dd hx0.le
    rwa [div_mul_cancel₀ _ hx0.ne'] at this
  have e : Real.log x ^ 2 - Real.log y ^ 2 = (Real.log x - Real.log y) * (Real.log x + Real.log y) := by ring
  rw [e, abs_mul, abs_of_pos (add_pos lx0 ly0)]
  have hd := abs_nonneg (Real.log x - Real.log y)
  have h6 : |Real.log x - Real.log y| * s * s ≤ 4 := by
    have : |Real.log x - Real.log y| * s * s = |Real.log x - Real.log y| * x := by rw [mul_assoc, hs2]
    linarith
  have h7 : |Real.log x - Real.log y| * s * 24 ≤ 4 := by
    have : 0 ≤ |Real.log x - Real.log y| * s := by positivity
    nlinarith
  calc |Real.log x - Real.log y| * (Real.log x + Real.log y)
      ≤ |Real.log x - Real.log y| * (6 * s) := by
        apply mul_le_mul_of_nonneg_left _ hd
        linarith
    _ ≤ 1 := by nlinarith

lemma threshold_bounds {h α : ℝ} (hh : Real.exp 576 ≤ h) (h1 : h / 4 ≤ α) (h2 : α ≤ 3 * h) :
    Real.exp (-1) / 4 ≤ (Real.sqrt h)⁻¹ * Real.exp (Real.log (Real.log h) ^ 2) / 2 * α ^ (1 / 2 : ℝ) *
        Real.exp (-(Real.log (Real.log α) ^ 2)) ∧
    (Real.sqrt h)⁻¹ * Real.exp (Real.log (Real.log h) ^ 2) / 2 * α ^ (1 / 2 : ℝ) *
        Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ Real.exp 1 := by
  have hpos : 0 < h := lt_of_lt_of_le (Real.exp_pos _) hh
  have hα : 0 < α := lt_of_lt_of_le (by positivity) h1
  have hx : 576 ≤ Real.log h := (Real.le_log_iff_exp_le hpos).2 hh
  obtain ⟨b1, b2⟩ := log_bounds hh h1 h2
  have hD := abs_le.1 (sq_loglog_diff hx b1 b2)
  have sh : 0 < Real.sqrt h := Real.sqrt_pos.2 hpos
  have r1 : Real.sqrt h / 2 ≤ Real.sqrt α := by
    apply Real.le_sqrt_of_sq_le
    have := Real.sq_sqrt hpos.le
    nlinarith
  have r2 : Real.sqrt α ≤ 2 * Real.sqrt h := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have := Real.sq_sqrt hpos.le
    nlinarith
  have hE : (Real.sqrt h)⁻¹ * Real.exp (Real.log (Real.log h) ^ 2) / 2 * α ^ (1 / 2 : ℝ) *
        Real.exp (-(Real.log (Real.log α) ^ 2)) =
      (Real.sqrt α / Real.sqrt h) * Real.exp (Real.log (Real.log h) ^ 2 - Real.log (Real.log α) ^ 2) / 2 := by
    rw [← Real.sqrt_eq_rpow, sub_eq_add_neg, Real.exp_add]
    field_simp
  rw [hE]
  have q1 : 1 / 2 ≤ Real.sqrt α / Real.sqrt h := by
    rw [le_div_iff₀ sh]; linarith
  have q2 : Real.sqrt α / Real.sqrt h ≤ 2 := by
    rw [div_le_iff₀ sh]; linarith
  have e1 : Real.exp (-1) ≤ Real.exp (Real.log (Real.log h) ^ 2 - Real.log (Real.log α) ^ 2) :=
    Real.exp_le_exp.2 hD.1
  have e2 : Real.exp (Real.log (Real.log h) ^ 2 - Real.log (Real.log α) ^ 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 hD.2
  have e0 := Real.exp_pos (-1)
  constructor
  · nlinarith [mul_le_mul q1 e1 e0.le (by positivity)]
  · nlinarith [mul_le_mul q2 e2 (Real.exp_pos _).le (by norm_num)]

lemma cover_bounds {h α : ℝ} (hh : Real.exp 576 ≤ h) (h1 : h / 4 ≤ α) (h2 : α ≤ 3 * h) :
    1 / 4 * Real.log α ^ 2 ≤ (⌈Real.log h ^ 2⌉₊ : ℝ) ∧ (⌈Real.log h ^ 2⌉₊ : ℝ) ≤ 8 * Real.log α ^ 2 := by
  have hpos : 0 < h := lt_of_lt_of_le (Real.exp_pos _) hh
  have hx : 576 ≤ Real.log h := (Real.le_log_iff_exp_le hpos).2 hh
  obtain ⟨b1, b2⟩ := log_bounds hh h1 h2
  have c1 := Nat.le_ceil (Real.log h ^ 2)
  have c2 := Nat.ceil_lt_add_one (sq_nonneg (Real.log h))
  constructor
  · nlinarith
  · nlinarith

lemma sq_log_le {x : ℝ} (hx : 576 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
  have hx0 : 0 < x := by linarith
  have hs2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hs24 : 24 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  set s := Real.sqrt x with hs
  have hs0 : 0 < s := by linarith
  have h1 : Real.log s ≤ 2 * Real.sqrt s := log_le_two_sqrt hs0
  have h2 : Real.log x = 2 * Real.log s := by
    rw [hs, Real.log_sqrt hx0.le]; ring
  have h3 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
  have lx0 : 0 < Real.log x := Real.log_pos (by linarith)
  have h4 : Real.log x ≤ 4 * Real.sqrt s := by linarith
  have h5 : Real.log x ^ 2 ≤ (4 * Real.sqrt s) ^ 2 := pow_le_pow_left₀ lx0.le h4 2
  nlinarith

lemma loop_bound {ε h α θ : ℝ} (hε : 0 < ε) (hh : Real.exp 576 ≤ h) (hx : 16 / ε ≤ Real.log h)
    (h1 : h / 4 ≤ α) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) :
    2 * Real.exp (Real.log (Real.log h) ^ 2) ^ θ ≤ ε * α := by
  have hpos : 0 < h := lt_of_lt_of_le (Real.exp_pos _) hh
  have hx576 : 576 ≤ Real.log h := (Real.le_log_iff_exp_le hpos).2 hh
  have hq := sq_log_le hx576
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have e1 : Real.exp (Real.log (Real.log h) ^ 2 * θ) ≤ Real.exp (Real.log h / 2) := by
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (Real.log (Real.log h))]
  have e2 : Real.log h / 2 + 1 ≤ Real.exp (Real.log h / 2) := by
    have := Real.add_one_le_exp (Real.log h / 2); linarith
  have e3 : Real.exp (Real.log h) = Real.exp (Real.log h / 2) * Real.exp (Real.log h / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.exp_log hpos] at e3
  have hε2 : 16 ≤ ε * Real.log h := by
    have := mul_le_mul_of_nonneg_left hx hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have e4 : 8 ≤ ε * Real.exp (Real.log h / 2) := by nlinarith
  have e5 := Real.exp_pos (Real.log h / 2)
  nlinarith

theorem scale_clause (h d α βin : ℝ) (_hd : 0 < d) (h12 : 12 ≤ h) (h3d : 3 * d ≤ h)
    (hl : (h + d) / 2 ≤ βin) (hu : βin ≤ 2 * (h + d)) (hdr : |βin - α - d| ≤ d / 4) :
    h / 4 ≤ α ∧ α ≤ 3 * h := by
  obtain ⟨a1, a2⟩ := abs_le.1 hdr
  constructor <;> linarith

theorem proof : T10_1.Stmt := by
  refine ⟨scale_clause, 1 / 4 * Real.exp (-1), Real.exp 1, 1 / 4, 8, by positivity, by norm_num, ?_⟩
  intro ε hε
  refine ⟨Real.exp (max 576 (16 / ε)), ?_, ?_⟩
  · have := Real.add_one_le_exp (max 576 (16 / ε))
    have := le_max_left 576 (16 / ε)
    linarith
  intro Gg a m α hh h1 h2
  have hpos : 0 < a.clock.hatBeta m := lt_of_lt_of_le (Real.exp_pos _) hh
  have hh576 : Real.exp 576 ≤ a.clock.hatBeta m :=
    le_trans (Real.exp_le_exp.2 (le_max_left _ _)) hh
  have hx : 16 / ε ≤ Real.log (a.clock.hatBeta m) :=
    le_trans (le_max_right _ _) ((Real.le_log_iff_exp_le hpos).2 hh)
  refine ⟨?_, ?_, ?_⟩
  · have := threshold_bounds hh576 h1 h2
    unfold YM.RG.Calendar.threshold YM.RG.Calendar.hatCoupling YM.RG.Calendar.monitor
    exact ⟨by linarith [this.1], this.2⟩
  · have := cover_bounds hh576 h1 h2
    unfold YM.RG.Calendar.coverSize
    exact this
  · have hθ := a.fits.thetaRange m
    have hJ : (4 : ℝ) ≤ ((a.clock.J m : ℕ) : ℝ) := by exact_mod_cast a.clock.adm m
    have : a.clock.theta (a.clock.J m) ≤ 1 / 4 :=
      hθ.2.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hJ)
    unfold YM.RG.Calendar.loopCap YM.RG.Calendar.monitor
    exact loop_bound hε hh576 hx h1 hθ.1 this

end Bridge.T10_1
