module

public import YMFlow.Lib.Laplace.RQ4

/-!
# Laplace's method on a smaller region

If `R' ⊆ R` contains the balls `closedBall (c B) ρ'`, the integrals over `R'` and over `R` differ by
`O(e^{-φ(c(B),B)/s²} e^{-λρ'²/(2s²)})`, while the one over `R` is at least `const · s^d e^{-φ(c(B),B)/s²}`
(`LapSetup.expansion`); so their logarithms differ by `O(s⁶)`.

Taken from `YMFlow.M3.Proofs.Reproduction.LapRegion`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric

namespace YMFlow.Lib.Laplace

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι}
  {A : EuclideanSpace ℝ ι × P × ℝ → ℝ} {R Kc : Set (EuclideanSpace ℝ ι)} {r₀ r₁ ρ lam : ℝ}

/-- **The integral on a smaller region.** -/
theorem LapSetup.region (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {R' : Set (EuclideanSpace ℝ ι)}
    (hR' : MeasurableSet R') (hR'R : R' ⊆ R) {r ρ' : ℝ} (hρ' : 0 < ρ') (hr : r ≤ r₀)
    (hb : ∀ B ∈ closedBall (0 : P) r, closedBall (c B) ρ' ⊆ R') :
    ∃ s₁ C : ℝ, 0 < s₁ ∧ ∀ B ∈ closedBall (0 : P) r, ∀ s ∈ Ioc 0 s₁,
      0 < lapI φ A R' B s ∧ |Real.log (lapI φ A R' B s) - Real.log (lapI φ A R B s)| ≤ C * s ^ 6 := by
  obtain ⟨G, hG, -, s₀, C₀, hs₀, hexp⟩ := h.expansion
  obtain ⟨MG, hMG⟩ := ((isCompact_closedBall (0 : P) r₀).prod (isCompact_Icc (a := (0 : ℝ)) (b := s₀))
    ).exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨CA, hCA⟩ := (h.hKc.prod ((isCompact_closedBall (0 : P) r₁).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).exists_bound_of_continuousOn h.hA.continuous.continuousOn
  set d := Fintype.card ι
  set m := Real.exp (-(MG + C₀ * s₀ ^ 6)) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have ha : 0 < lam * ρ' ^ 2 / 2 := by have := h.hlam; positivity
  obtain ⟨Kx, hKx, hKxe⟩ := exp_neg_div_sq_le ha (d + 3)
  set V := volume.real Kc
  set C' := max CA 0 * V * Kx / m with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨min s₀ (min 1 (1 / (2 * C' + 2))), 4 * C', lt_min hs₀ (lt_min one_pos (by positivity)),
    fun B hB s hs => ?_⟩
  have hs0 := hs.1
  have hss₀ : s ≤ s₀ := hs.2.trans (min_le_left _ _)
  have hs1 : s ≤ 1 := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsC : s ≤ 1 / (2 * C' + 2) := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hB₀ : B ∈ closedBall (0 : P) r₀ := closedBall_subset_closedBall hr hB
  have hB₁ : B ∈ closedBall (0 : P) r₁ := closedBall_subset_closedBall (hr.trans h.hr.le) hB
  obtain ⟨hYp, hYl⟩ := hexp B hB₀ s ⟨hs0, hss₀⟩
  set Y := lapI φ A R B s
  set e₁ := Real.exp (-(φ (c B, B) / s ^ 2)) with he₁
  -- the lower bound of `Y`
  have hGb : |G (B, s)| ≤ MG := by
    have := hMG (B, s) ⟨hB₀, hs0.le, hss₀⟩; rwa [Real.norm_eq_abs] at this
  have hYlow : s ^ d * e₁ * m ≤ Y := by
    have h1 : Real.log (s ^ d * e₁ * m) ≤ Real.log Y := by
      rw [Real.log_mul (by positivity) hm0.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp, hm, Real.log_exp]
      have h6 : C₀ * s ^ 6 ≤ C₀ * s₀ ^ 6 := by
        have : 0 ≤ C₀ := by nlinarith [(abs_nonneg _).trans hYl, pow_pos hs0 6]
        gcongr
      have := (abs_le.1 hYl).1
      have := (abs_le.1 hGb).2
      linarith
    exact (Real.log_le_log_iff (by positivity) hYp).1 h1
  -- the difference
  have hint : ∀ S : Set (EuclideanSpace ℝ ι), MeasurableSet S → S ⊆ Kc →
      Integrable (S.indicator fun y => A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2))) := fun S hS hSK =>
    (((h.continuous_integrand B s).continuousOn.integrableOn_compact h.hKc).mono_set hSK).integrable_indicator hS
  have hdiff : lapI φ A R B s - lapI φ A R' B s =
      ∫ y in R \ R', A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)) := by
    unfold lapI
    rw [← integral_sub (hint R h.hR h.hRK) (hint R' hR' (hR'R.trans h.hRK)),
      ← integral_indicator (h.hR.diff hR')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hyR' : y ∈ R'
    · simp [indicator, hyR', hR'R hyR']
    · by_cases hyR : y ∈ R <;> simp [indicator, hyR, hyR']
  have hpt : ∀ y ∈ R \ R', ‖A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2))‖ ≤
      max CA 0 * (e₁ * (Kx * s ^ (2 * (d + 3)))) := by
    intro y hy
    have hyK : y ∈ Kc := h.hRK hy.1
    have hfar : ρ' < ‖y - c B‖ := by
      by_contra hle
      exact hy.2 (hb B hB (by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 hle))
    have hlow := h.phi_lower hB₁ hyK
    have hsq : ρ' ^ 2 ≤ ‖y - c B‖ ^ 2 := pow_le_pow_left₀ hρ'.le hfar.le 2
    have hφy : φ (c B, B) + lam * ρ' ^ 2 / 2 ≤ φ (y, B) := by
      have := mul_le_mul_of_nonneg_left hsq (by linarith [h.hlam] : 0 ≤ lam / 2); nlinarith
    have hs2 : 0 < s ^ 2 := by positivity
    have hexpb : Real.exp (-(φ (y, B) / s ^ 2)) ≤ e₁ * (Kx * s ^ (2 * (d + 3))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hKxe s hs0) (Real.exp_pos _).le)
      rw [he₁, ← Real.exp_add, Real.exp_le_exp]
      have h3 : (φ (c B, B) + lam * ρ' ^ 2 / 2) / s ^ 2 ≤ φ (y, B) / s ^ 2 :=
        div_le_div_of_nonneg_right hφy hs2.le
      rw [add_div] at h3
      linarith
    have hAb : ‖A (y, B, s)‖ ≤ max CA 0 :=
      (hCA _ ⟨hyK, hB₁, hs0.le, hs1⟩).trans (le_max_left _ _)
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp]
    exact mul_le_mul hAb hexpb (Real.exp_pos _).le (le_max_right _ _)
  have hvol : volume (R \ R') < ⊤ := (measure_mono (sdiff_subset.trans h.hRK)).trans_lt h.hKc.measure_lt_top
  have hbd : |lapI φ A R' B s - Y| ≤ C' * s ^ 6 * Y := by
    rw [abs_sub_comm, hdiff, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const hvol hpt).trans ?_
    have hVR : volume.real (R \ R') ≤ V :=
      measureReal_mono (sdiff_subset.trans h.hRK) h.hKc.measure_lt_top.ne
    have hpow : s ^ (2 * (d + 3)) ≤ s ^ 6 * s ^ d := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hs0.le hs1 (by omega)
    calc max CA 0 * (e₁ * (Kx * s ^ (2 * (d + 3)))) * volume.real (R \ R')
        ≤ max CA 0 * (e₁ * (Kx * (s ^ 6 * s ^ d))) * V := by gcongr
      _ = C' * s ^ 6 * (s ^ d * e₁ * m) := by rw [hC']; field_simp
      _ ≤ C' * s ^ 6 * Y := by gcongr
  have hη : C' * s ^ 6 ≤ 1 / 2 := by
    have h6 : s ^ 6 ≤ s := by
      calc s ^ 6 ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
        _ = s := pow_one s
    calc C' * s ^ 6 ≤ C' * (1 / (2 * C' + 2)) := by gcongr; exact h6.trans hsC
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hXp, hlog⟩ := _root_.YMFlow.Lib.Misc.abs_log_sub_le hYp hη hbd
  exact ⟨hXp, hlog.trans (by nlinarith [pow_pos hs0 6])⟩

end YMFlow.Lib.Laplace
