module

public import SigmaModel.Statements.FieldLimit.Increments
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! FieldShortRefinement, L8107–L8114 and L8125–L8136.
Stiffness selection and the scalar bounds for short refinements. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open Real Filter

/-- The physical period exceeds any fixed multiple of the observation length
when the remaining stiffness is sufficiently large. -/
theorem period_large {n : ℕ} (hn : 3 ≤ n) {a A : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ β r B : ℝ, M ≤ B → IsRemaining n β r B →
      2 * (A * r + 1) ≤ a * rBeta n β := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  let M := max 1 (((n : ℝ) - 2) * (2 * (A + 1) / a) / (2 * π - 1))
  refine ⟨M, le_max_left _ _, fun β r B hB hr => ?_⟩
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hB
  have hB0 : 0 < B := by linarith
  have hr0 : 0 < r := by linarith [hr.1]
  have hΦ : 2 * (A + 1) / a ≤ logLength n B := by
    have h := (div_le_iff₀ (show 0 < 2 * π - 1 by linarith [pi_gt_three])).mp
      ((le_max_right _ _).trans hB)
    unfold logLength
    apply (le_div_iff₀ hd).mpr
    nlinarith [log_le_sub_one_of_pos hB0]
  have he : rBeta n β = r * exp (logLength n B) := by
    unfold rBeta
    rw [show logLength n β = log r + logLength n B by linarith [hr.2.2.2],
      exp_add, exp_log hr0]
  have hbound : 2 * (A + 1) ≤ a * exp (logLength n B) := by
    have h : 2 * (A + 1) / a ≤ exp (logLength n B) := by
      linarith [add_one_le_exp (logLength n B)]
    exact (div_le_iff₀ ha).mp h |>.trans_eq (mul_comm _ _)
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hbound hr0.le, hr.1]

/-- For a stiffness ratio bounded by the short-time target, the mobility
factor costs at most the corresponding inverse square root of time. -/
theorem ratio_bound {n : ℕ} (hn : 3 ≤ n) {b B δ K : ℝ}
    (hB : 0 < B) (hb : B ≤ b)
    (h : b ≤ K * B / sqrt δ) :
    (b / B) ^ (((n : ℝ) - 2)⁻¹) ≤ K / sqrt δ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : ((n : ℝ) - 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  have hratio : 1 ≤ b / B := (one_le_div hB).mpr hb
  calc
    _ ≤ (b / B) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hratio hexp
    _ = b / B := rpow_one _
    _ ≤ K / sqrt δ := by
      apply (div_le_iff₀ hB).mpr
      convert h using 1
      ring

/-- For large remaining stiffness the rounded observation scale costs at most
a factor two in stiffness. -/
theorem rounded_strength (C D : ℝ) (hC : 0 < C) (hD : 0 < D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ B b m : ℝ, M ≤ B → B ≤ b → 0 < m →
      m ≤ D * b ^ (1 / 6 : ℝ) → b - B ≤ C * log (2 * m) → b ≤ 2 * B := by
  have he := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop)
    (c := 1 / C) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  let T := max 1 (max M (4 * |C * log (2 * D)|))
  refine ⟨T, le_max_left _ _, fun B b m hB hb hm hmb hlog => ?_⟩
  have ht : T ≤ b := hB.trans hb
  have hb0 : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hs := hM b ((le_max_left M _).trans ((le_max_right (1 : ℝ) _).trans ht))
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hb0.le] at hs
  have hlogb : C * log b ≤ b := by
    have h := (le_abs_self (log b)).trans hs
    have h' := mul_le_mul_of_nonneg_left h hC.le
    rw [← mul_assoc, mul_one_div, div_self hC.ne', one_mul] at h'
    exact h'
  have hconst : 4 * |C * log (2 * D)| ≤ b :=
    (le_max_right M _).trans ((le_max_right (1 : ℝ) _).trans ht)
  have hlog' := log_le_log (show 0 < 2 * m by positivity)
    (show 2 * m ≤ 2 * D * b ^ (1 / 6 : ℝ) by linarith)
  rw [log_mul (by positivity : 2 * D ≠ 0) (by positivity), log_rpow hb0] at hlog'
  have h := mul_le_mul_of_nonneg_left hlog' hC.le
  nlinarith [le_abs_self (C * log (2 * D))]

/-- L8114. Select the finer level and an ancestor half way back to the
observation scale. The longer gap also gives the required radial accuracy. -/
theorem select_level {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {gap : ℝ} (hgap : 0 < gap) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {β B r δ : ℝ} {k : ℕ} {S : ℕ → ℝ},
      M ≤ B → 0 < δ → δ ≤ 1 → S 0 = β → B ≤ S k → S k ≤ 2 * B →
      (L : ℝ) ^ k ≤ r → (∀ j ≤ k, IsRemaining n β ((L : ℝ) ^ j) (S j)) →
      4 * B / sqrt δ < β →
      ∃ i j : ℕ, i ≤ j ∧ j ≤ k ∧
        4 * B / sqrt δ ≤ S i ∧ S i ≤ (4 + 2 * stiffGamma n L) * B / sqrt δ ∧
        gap * log (S i) ≤ (j - i : ℕ) ∧ (L : ℝ) ^ j / r ≤ (S i)⁻¹ ^ 3 := by
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog := log_pos hL'
  let c := log L / (8 * stiffGamma n L)
  have hc : 0 < c := by dsimp [c]; positivity
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 c hc).eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp he
  have hl := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop)
    (c := (16 * stiffGamma n L * gap)⁻¹) (by positivity)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hl
  let M := max 1 (max M₁ (max M₂ (16 * stiffGamma n L)))
  refine ⟨M, le_max_left _ _, ?_⟩
  intro β B r δ k S hB hδ hδ₁ hS0 hBk hSk hr hS hβ
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hB
  have hsδ : 0 < sqrt δ := sqrt_pos.mpr hδ
  have hsδ₁ : sqrt δ ≤ 1 := by simpa using sqrt_le_sqrt hδ₁
  have ht : 4 * B ≤ 4 * B / sqrt δ := le_div_self (by positivity) hsδ hsδ₁
  have hfail : ∃ l, S l < 4 * B / sqrt δ := ⟨k, by linarith⟩
  let l := Nat.find hfail
  have hlk : l ≤ k := Nat.find_min' hfail (by linarith : S k < 4 * B / sqrt δ)
  have hl0 : 0 < l := by
    by_contra! h
    have hz : l = 0 := by omega
    have hf := Nat.find_spec hfail
    change S l < _ at hf
    rw [hz, hS0] at hf
    linarith
  let i := l - 1
  have hik : i ≤ k := by dsimp [i]; omega
  have hi : 4 * B / sqrt δ ≤ S i := le_of_not_gt (Nat.find_min hfail (by
    dsimp [i]; omega : i < l))
  have hnext : S l < 4 * B / sqrt δ := Nat.find_spec hfail
  have hanti (v : ℕ) (hv : v ≤ k) : S k ≤ S v :=
    SpinPredictionBounds.remaining_anti hn hL (hS v hv) (hS k le_rfl) hv
  have hSi : 1 ≤ S i := hB1.trans (hBk.trans (hanti i hik))
  have hstep := (SpinPredictionBounds.remaining_spacing hn hL (hS i hik) (hS l hlk)
    (by dsimp [i]; omega) (hB1.trans (hBk.trans (hanti l hlk)))).2
  rw [show l - i = 1 by dsimp [i]; omega, Nat.cast_one, mul_one] at hstep
  have hup : S i ≤ (4 + 2 * stiffGamma n L) * B / sqrt δ := by
    apply (le_div_iff₀ hsδ).mpr
    have h := (lt_div_iff₀ hsδ).mp hnext
    nlinarith [mul_nonneg (sub_nonneg.mpr hsδ₁) hγ.le,
      mul_nonneg (sub_nonneg.mpr hB1) hγ.le]
  have hgap' := (SpinPredictionBounds.remaining_spacing hn hL (hS i hik)
    (hS k le_rfl) hik (hB1.trans hBk)).2
  have hdepth : S i ≤ 4 * stiffGamma n L * (k - i : ℕ) := by linarith
  let j := i + (k - i) / 2
  have hij : i ≤ j := by dsimp [j]; omega
  have hjk : j ≤ k := by dsimp [j]; omega
  have hhalf : (k - i : ℕ) ≤ 2 * (j - i) + 1 := by dsimp [j]; omega
  have hhalf' : (k - i : ℕ) ≤ 2 * (k - j) := by dsimp [j]; omega
  have hcast : (k - i : ℝ) ≤ 2 * ((j - i : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhalf
  have hcast' : ((k - i : ℕ) : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ) := by
    exact_mod_cast hhalf'
  have hM' : M ≤ S i := hB.trans (hBk.trans (hanti i hik))
  have hlarge : 16 * stiffGamma n L ≤ S i :=
    (le_max_right M₂ _).trans ((le_max_right M₁ _).trans ((le_max_right (1 : ℝ) _).trans hM'))
  have hlogi := hM₂ (S i)
    ((le_max_left M₂ _).trans ((le_max_right M₁ _).trans ((le_max_right (1 : ℝ) _).trans hM')))
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (zero_le_one.trans hSi)] at hlogi
  have hlogi' : gap * log (S i) ≤ S i / (16 * stiffGamma n L) := by
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlogi) hgap.le
    have he : gap * ((16 * stiffGamma n L * gap)⁻¹ * S i) =
        S i / (16 * stiffGamma n L) := by field_simp
    rwa [he] at h
  have hdepth' : S i / (8 * stiffGamma n L) ≤ ((k - j : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * stiffGamma n L)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hcast' hγ.le]
  refine ⟨i, j, hij, hjk, hi, hup, hlogi'.trans ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 16 * stiffGamma n L)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show ((k - i : ℕ) : ℝ) ≤
      2 * ((j - i : ℕ) : ℝ) + 1 by exact_mod_cast hhalf) hγ.le]
  · have hr0 : 0 < r := (pow_pos (by linarith : 0 < (L : ℝ)) k).trans_le hr
    have hpow : (L : ℝ) ^ j / r ≤ exp (-c * S i) := by
      calc
        _ ≤ (L : ℝ) ^ j / (L : ℝ) ^ k := by gcongr
        _ = exp (-(((k - j : ℕ) : ℝ) * log L)) := by
          have hL0 : 0 < (L : ℝ) := by linarith
          rw [← exp_log (div_pos (pow_pos hL0 _) (pow_pos hL0 _))]
          congr 1
          rw [log_div (pow_ne_zero _ hL0.ne') (pow_ne_zero _ hL0.ne'),
            log_pow, log_pow, Nat.cast_sub hjk]
          ring
        _ ≤ _ := by
          apply exp_le_exp.mpr
          dsimp [c]
          have he : log (L : ℝ) / (8 * stiffGamma n L) * S i =
              S i / (8 * stiffGamma n L) * log L := by ring
          rw [neg_mul, he]
          linarith only [mul_le_mul_of_nonneg_right hdepth' hlog.le]
    have hdec := hM₁ (S i) ((le_max_left M₁ _).trans ((le_max_right (1 : ℝ) _).trans hM'))
    change (S i) ^ (3 : ℝ) * exp (-c * S i) < 1 at hdec
    rw [rpow_ofNat] at hdec
    refine hpow.trans ?_
    rw [inv_pow, ← one_div]
    apply (le_div_iff₀ (by positivity : 0 < S i ^ 3)).mpr
    linarith [show exp (-c * S i) * S i ^ 3 < 1 by simpa [mul_comm] using hdec]

end SigmaModel.FieldShortRefinementAux
