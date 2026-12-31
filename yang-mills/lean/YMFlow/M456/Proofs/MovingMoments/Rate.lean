module

public import YMFlow.M456.Proofs.MovingMoments.PartI
public import YMFlow.M456.Proofs.MovingMoments.Num

/-!
# l.movingmoments: the errors at the radius `r = 4s` (13:285)

With `s ≥ 1`, `s¹⁸α^{-1/2} ≤ 1`, `α ≥ 1` and `Λ ≤ λ₀s⁴`: `(resB)^{1/2} ≤ c₁/s` and `ΛD + C_l r^{-4} ≤ c₂/s`
("Since $(1+r)^9\le C\alpha^{9\theta_0}=C\alpha^{\nf14}$, $r^{-4}\le C\alpha^{-4\theta_0}$ and $\theta_0\le\nf18$").
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

theorem pow_mul_le_one {t η : ℝ} (ht : 1 ≤ t) (hη : 0 ≤ η) (h : t ^ 18 * η ≤ 1) {k : ℕ} (hk : k ≤ 18) :
    t ^ k * η ≤ 1 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hk) hη).trans h

theorem pow_mul_sq_le_one {t η : ℝ} (ht : 1 ≤ t) (hη : 0 ≤ η) (h : t ^ 18 * η ≤ 1) {k : ℕ} (hk : k ≤ 36) :
    t ^ k * η ^ 2 ≤ 1 := by
  have h0 : 0 ≤ t ^ 18 * η := by positivity
  have h2 : (t ^ 18 * η) ^ 2 ≤ 1 := by nlinarith
  calc t ^ k * η ^ 2 ≤ t ^ 36 * η ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hk) (sq_nonneg η)
    _ = (t ^ 18 * η) ^ 2 := by ring
    _ ≤ 1 := h2

/-- The constant of the residual. -/
def rK₁ (N : ℕ) (Cl V₁ Cr lam : ℝ) : ℝ :=
  Cl + V₁ + 10 * lam * Cr + 5 * lam ^ 2 * Cr + (25 * cdC N + (N : ℝ) ^ 2 / 2) * lam ^ 2

section

variable {N : ℕ} {s : ℕ} {α Cl V₁ Cr lam Λ : ℝ}

/-- `t⁴ resB ≤ K₁` at `r = 4s`. -/
theorem resB_le (hs : 1 ≤ s) (hα : 1 ≤ α) (hη : (s : ℝ) ^ 18 * α ^ (-(1 / 2 : ℝ)) ≤ 1) (hCl : 0 ≤ Cl)
    (hV : 0 ≤ V₁) (hCr : 0 ≤ Cr) (hlam : 0 ≤ lam) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ lam * (s : ℝ) ^ 4) :
    resB N (4 * s) α Cl V₁ Λ (Cr * (1 + ((4 * s : ℕ) : ℝ)) * α ^ (-(1 / 2 : ℝ))) ≤
      rK₁ N Cl V₁ Cr lam / (s : ℝ) ^ 4 := by
  set t : ℝ := (s : ℝ)
  set η := α ^ (-(1 / 2 : ℝ))
  have ht : 1 ≤ t := Nat.one_le_cast.mpr hs
  have ht0 : 0 < t := by linarith
  have hη0 : 0 ≤ η := Real.rpow_nonneg (by linarith) _
  have hαi : α⁻¹ = η ^ 2 := by rw [sq, rpow_half_mul (by linarith)]
  have hr : ((4 * s : ℕ) : ℝ) = 4 * t := by push_cast; ring
  unfold resB rK₁
  rw [hr]
  have hD : Cr * (1 + 4 * t) * η ≤ 5 * Cr * t * η := by
    have : 1 + 4 * t ≤ 5 * t := by linarith
    have := mul_le_mul_of_nonneg_left this hCr
    nlinarith
  set D := Cr * (1 + 4 * t) * η
  have hD0 : 0 ≤ D := by positivity
  rw [le_div_iff₀ (by positivity)]
  have e1 : (4 * t) ^ (-4 : ℤ) * t ^ 4 ≤ 1 := by
    rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, inv_mul_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht 4, pow_pos ht0 4]
  have t1 : Cl * (4 * t) ^ (-4 : ℤ) * t ^ 4 ≤ Cl := by
    calc Cl * (4 * t) ^ (-4 : ℤ) * t ^ 4 = Cl * ((4 * t) ^ (-4 : ℤ) * t ^ 4) := by ring
      _ ≤ Cl * 1 := mul_le_mul_of_nonneg_left e1 hCl
      _ = Cl := mul_one Cl
  have t2 : V₁ * α⁻¹ * t ^ 4 ≤ V₁ := by
    rw [hαi]
    have := pow_mul_sq_le_one ht hη0 hη (k := 4) (by norm_num)
    nlinarith
  have hΛD : Λ * D * t ^ 4 ≤ 5 * lam * Cr := by
    have h9 := pow_mul_le_one ht hη0 hη (k := 9) (by norm_num)
    calc Λ * D * t ^ 4 ≤ (lam * t ^ 4) * (5 * Cr * t * η) * t ^ 4 := by gcongr
      _ = 5 * lam * Cr * (t ^ 9 * η) := by ring
      _ ≤ 5 * lam * Cr * 1 := by gcongr
      _ = 5 * lam * Cr := mul_one _
  have hΛ2 : Λ ^ 2 ≤ lam ^ 2 * t ^ 8 := by
    calc Λ ^ 2 ≤ (lam * t ^ 4) ^ 2 := pow_le_pow_left₀ hΛ0 hΛ 2
      _ = lam ^ 2 * t ^ 8 := by ring
  have t4 : Λ ^ 2 * D * t ^ 4 ≤ 5 * lam ^ 2 * Cr := by
    have h13 := pow_mul_le_one ht hη0 hη (k := 13) (by norm_num)
    calc Λ ^ 2 * D * t ^ 4 ≤ (lam ^ 2 * t ^ 8) * (5 * Cr * t * η) * t ^ 4 := by gcongr
      _ = 5 * lam ^ 2 * Cr * (t ^ 13 * η) := by ring
      _ ≤ 5 * lam ^ 2 * Cr * 1 := by gcongr
      _ = 5 * lam ^ 2 * Cr := mul_one _
  have hc0 : 0 ≤ cdC N := cdC_nonneg
  have t5 : (cdC N * (1 + 4 * t) ^ 2 + (N : ℝ) ^ 2 / 2) * α⁻¹ * Λ ^ 2 * t ^ 4 ≤
      (25 * cdC N + (N : ℝ) ^ 2 / 2) * lam ^ 2 := by
    have h14 := pow_mul_sq_le_one ht hη0 hη (k := 14) (by norm_num)
    have hq : cdC N * (1 + 4 * t) ^ 2 + (N : ℝ) ^ 2 / 2 ≤ (25 * cdC N + (N : ℝ) ^ 2 / 2) * t ^ 2 := by
      have h1 : (1 + 4 * t) ^ 2 ≤ 25 * t ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hc0, mul_le_mul_of_nonneg_left h2 (by positivity :
        (0 : ℝ) ≤ (N : ℝ) ^ 2 / 2)]
    rw [hαi]
    calc (cdC N * (1 + 4 * t) ^ 2 + (N : ℝ) ^ 2 / 2) * η ^ 2 * Λ ^ 2 * t ^ 4
        ≤ ((25 * cdC N + (N : ℝ) ^ 2 / 2) * t ^ 2) * η ^ 2 * (lam ^ 2 * t ^ 8) * t ^ 4 := by gcongr
      _ = (25 * cdC N + (N : ℝ) ^ 2 / 2) * lam ^ 2 * (t ^ 14 * η ^ 2) := by ring
      _ ≤ (25 * cdC N + (N : ℝ) ^ 2 / 2) * lam ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  nlinarith

/-- `(resB)^{1/2} ≤ K₁^{1/2}/s`. -/
theorem sqrt_resB_le (hs : 1 ≤ s) (hα : 1 ≤ α) (hη : (s : ℝ) ^ 18 * α ^ (-(1 / 2 : ℝ)) ≤ 1) (hCl : 0 ≤ Cl)
    (hV : 0 ≤ V₁) (hCr : 0 ≤ Cr) (hlam : 0 ≤ lam) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ lam * (s : ℝ) ^ 4) :
    Real.sqrt (resB N (4 * s) α Cl V₁ Λ (Cr * (1 + ((4 * s : ℕ) : ℝ)) * α ^ (-(1 / 2 : ℝ)))) ≤
      Real.sqrt (rK₁ N Cl V₁ Cr lam) * (s : ℝ)⁻¹ := by
  have ht : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h := resB_le hs hα hη hCl hV hCr hlam hΛ0 hΛ (N := N)
  have hK : 0 ≤ rK₁ N Cl V₁ Cr lam := by
    unfold rK₁; have := cdC_nonneg (N := N); positivity
  calc _ ≤ Real.sqrt (rK₁ N Cl V₁ Cr lam / (s : ℝ) ^ 4) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (rK₁ N Cl V₁ Cr lam) * ((s : ℝ) ^ 2)⁻¹ := by
        rw [Real.sqrt_div' _ (by positivity), show (s : ℝ) ^ 4 = ((s : ℝ) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity), div_eq_mul_inv]
    _ ≤ Real.sqrt (rK₁ N Cl V₁ Cr lam) * (s : ℝ)⁻¹ := by
        gcongr
        nlinarith

/-- `ΛD + C_l r^{-4} ≤ (5λ₀C_r + C_l)/s`. -/
theorem lin_err_le (hs : 1 ≤ s) (hα : 1 ≤ α) (hη : (s : ℝ) ^ 18 * α ^ (-(1 / 2 : ℝ)) ≤ 1) (hCl : 0 ≤ Cl)
    (hCr : 0 ≤ Cr) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ lam * (s : ℝ) ^ 4) :
    Λ * (Cr * (1 + ((4 * s : ℕ) : ℝ)) * α ^ (-(1 / 2 : ℝ))) + Cl * (((4 * s : ℕ) : ℕ) : ℝ) ^ (-4 : ℤ) ≤
      (5 * lam * Cr + Cl) * (s : ℝ)⁻¹ := by
  set t : ℝ := (s : ℝ)
  set η := α ^ (-(1 / 2 : ℝ))
  have ht : 1 ≤ t := Nat.one_le_cast.mpr hs
  have ht0 : 0 < t := by linarith
  have hη0 : 0 ≤ η := Real.rpow_nonneg (by linarith) _
  have hr : ((4 * s : ℕ) : ℝ) = 4 * t := by push_cast; ring
  rw [hr]
  have hD : Cr * (1 + 4 * t) * η ≤ 5 * Cr * t * η := by
    have : 1 + 4 * t ≤ 5 * t := by linarith
    have := mul_le_mul_of_nonneg_left this hCr
    nlinarith
  have hlam : 0 ≤ lam * t ^ 4 := hΛ0.trans hΛ
  have h6 := pow_mul_le_one ht hη0 hη (k := 6) (by norm_num)
  have e1 : Λ * (Cr * (1 + 4 * t) * η) * t ≤ 5 * lam * Cr := by
    calc Λ * (Cr * (1 + 4 * t) * η) * t ≤ (lam * t ^ 4) * (5 * Cr * t * η) * t := by gcongr
      _ = 5 * (lam * t ^ 4) * Cr * t * η * t := by ring
      _ ≤ 5 * (lam * t ^ 4) * Cr * t * η * t := le_rfl
      _ = 5 * lam * Cr * (t ^ 6 * η) := by ring
      _ ≤ 5 * lam * Cr * 1 := by
          have hl : 0 ≤ lam := by
            by_contra hn; push Not at hn
            have : lam * t ^ 4 < 0 := mul_neg_of_neg_of_pos hn (by positivity)
            linarith
          gcongr
      _ = 5 * lam * Cr := mul_one _
  have e2 : Cl * (4 * t) ^ (-4 : ℤ) * t ≤ Cl := by
    have : (4 * t) ^ (-4 : ℤ) * t ≤ 1 := by
      rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, inv_mul_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht 3, pow_pos ht0 3]
    calc Cl * (4 * t) ^ (-4 : ℤ) * t = Cl * ((4 * t) ^ (-4 : ℤ) * t) := by ring
      _ ≤ Cl * 1 := mul_le_mul_of_nonneg_left this hCl
      _ = Cl := mul_one _
  rw [← div_eq_mul_inv, le_div_iff₀ ht0]
  nlinarith

end

end YMFlow.M456.Proofs.MovingMoments
