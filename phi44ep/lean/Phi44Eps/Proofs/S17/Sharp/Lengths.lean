module

public import Phi44Eps.Proofs.S17.Sharp.Inputs
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The lengths of the sharp lower junction

Paper `paper/phi44eps.tex`, e.junc.setting (line 7173) and lines 7217–7219, 7238. The proof is done for a rate `κ₁` with its own length `ℓ₁` and inverse mobility, where `κ₁ = κ` or `κ₁ = κ/2`, and with the lengths `R = Λ^kℓ` and
`r' = (ℓR)^{1/2}` of the rate `κ`. `Rate` contains what is used of these numbers. Since `ℓ ≤ ℓ₁ ≤ 2ℓ`, the constants change by at most a factor `2`. For a length `s ≥ ℓ₁` the identity is used at `ρ = tℓ₁` with
`t = (s/ℓ₁)^{1/30}` (`exists_short`).
-/

public section

open Real
open scoped ENNReal

namespace Phi44Eps.Proofs.Sharp

theorem alpha_mem {M : ObsModel} (hM : M.IsAdmissible) : 3 / 2 ≤ M.α ∧ M.α ≤ 8 / 5 := by
  have h1 := hM.ε_nonneg
  have h2 := hM.ε_le
  rw [ObsModel.α, alphaExp]
  constructor <;> linarith

/-- The rate `κ₁` with the length `ℓ₁`, and the lengths `R` and `r'`. -/
structure Rate (J : JunctionConstants) (M : ObsModel) (Rmax T κ R r : ℝ) : Prop where
  T_le : T ≤ Rmax
  good : M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2)
  rate_pos : 0 < κ
  len_ge : 4 * M.s₀ ≤ M.length (.ofReal T) κ
  R_le : R ≤ T
  ratio_ge : J.Λ ^ (J.k - 1) ≤ R / M.length (.ofReal T) κ
  len_le_R : M.length (.ofReal T) κ ≤ R
  log_le : log (R / M.length (.ofReal T) κ) ≤ J.Λ
  r_sq_ge : M.length (.ofReal T) κ * R / 2 ≤ r ^ 2
  len_le_r : M.length (.ofReal T) κ ≤ r
  r_le_R : r ≤ R
  one_le_invMob : 1 ≤ M.invMob (.ofReal T) κ
  invMob_eq : (M.invMob (.ofReal T) κ)⁻¹ = κ * M.length (.ofReal T) κ ^ M.α
  env : M.invMob (.ofReal T) κ ≤ 8 * M.slopeEnv J.slope T (M.length (.ofReal T) κ)

variable {c₁ D E Rmax T κ : ℝ} {J : JunctionConstants} {M : ObsModel}

theorem len_half_le (I : Inputs c₁ D E J M Rmax) (hT : T ≤ Rmax) (hg : M.IsGoodRate J T (κ / 2)) :
    M.length (.ofReal T) κ ≤ M.length (.ofReal T) (κ / 2) ∧ M.length (.ofReal T) (κ / 2) ≤ 2 * M.length (.ofReal T) κ ∧ M.length (.ofReal T) (κ / 2) ^ M.α ≤ 2 * M.length (.ofReal T) κ ^ M.α := by
  have hM := I.adm
  have hs0 := hM.s₀_pos
  obtain ⟨hα, -⟩ := alpha_mem hM
  have hκ : 0 < κ := by linarith [hg.rate_pos]
  have h1 := I.good T κ hT (.inr hg)
  have hΛ := I.Λ_ge'
  have hT4 : 4 * M.s₀ ≤ T := by
    have h2 : 4 * M.s₀ ≤ M.length (.ofReal T) κ := le_trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2 * J.Λ)]) hs0.le) h1.1
    have h3 : 0 ≤ T := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg (by linarith : 0 ≤ J.Λ) (-J.k)) (not_le.1 h).le
      linarith
    have h4 : J.Λ ^ (-J.k) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [I.k_ge])
    nlinarith
  have hT' : ENNReal.ofReal (4 * M.s₀) ≤ .ofReal T := ENNReal.ofReal_le_ofReal hT4
  have h2 := lengthSlopes M hM _ hT' κ hκ
  have h3 := lengthSlopes M hM _ hT' (κ / 2) (by linarith)
  have h4 : M.length (.ofReal T) (κ / 2) ^ M.α ≤ 2 * M.length (.ofReal T) κ ^ M.α := h2.2.2.2.2.2.2.2.2.2.1
  have hanti := (lengthBijection M hM _ hT').2.1
  refine ⟨(hanti (Set.mem_Ioi.2 (by linarith : 0 < κ / 2)) (Set.mem_Ioi.2 hκ) (by linarith)).le, ?_, h4⟩
  refine (rpow_le_rpow_iff h3.1.le (by linarith [h2.1]) (by linarith : 0 < M.α)).1 (h4.trans ?_)
  rw [mul_rpow zero_le_two h2.1.le]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg h2.1.le _)
  calc (2 : ℝ) = 2 ^ (1 : ℝ) := (rpow_one 2).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- The numbers `R = Λ^kℓ` and `r' = (ℓR)^{1/2}` for a length `ℓ₁` between `ℓ` and `2ℓ`. -/
private theorem lengths_scalar {Λ k ℓ ℓ₁ R r : ℝ} (hΛ : 100 ≤ Λ) (hk : 2 ≤ k) (hp : Λ ^ (10 * k) ≤ exp (Λ / 2)) (hℓ : 0 < ℓ) (h1 : ℓ ≤ ℓ₁) (h2 : ℓ₁ ≤ 2 * ℓ) (hR : R = Λ ^ k * ℓ) (hr : r = √(ℓ * R)) :
    Λ ^ (k - 1) ≤ R / ℓ₁ ∧ ℓ₁ ≤ R ∧ log (R / ℓ₁) ≤ Λ ∧ ℓ₁ * R / 2 ≤ r ^ 2 ∧ ℓ₁ ≤ r ∧ r ≤ R := by
  have hΛ0 : 0 < Λ := by linarith
  have hℓ₁ : 0 < ℓ₁ := by linarith
  set P := Λ ^ (k - 1) with hP
  have hP2 : 2 ≤ P := by
    calc (2 : ℝ) ≤ Λ ^ (1 : ℝ) := by rw [rpow_one]; linarith
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hk2 : Λ ^ k = Λ * P := by
    rw [hP, rpow_sub_one hΛ0.ne']
    field_simp
  rw [hk2] at hR
  have h3 : P * ℓ₁ ≤ R := by
    have h4 : P * ℓ₁ ≤ P * (2 * ℓ) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : 0 < P * ℓ := by positivity
    have h6 : 100 * (P * ℓ) ≤ Λ * (P * ℓ) := mul_le_mul_of_nonneg_right hΛ h5.le
    linarith
  have h4 : 2 * ℓ₁ ≤ P * ℓ₁ := mul_le_mul_of_nonneg_right hP2 hℓ₁.le
  have hR0 : 0 < R := by linarith
  have hr2 : r ^ 2 = ℓ * R := by rw [hr, sq_sqrt (by positivity)]
  have hr0 : 0 ≤ r := hr ▸ sqrt_nonneg _
  refine ⟨(le_div_iff₀ hℓ₁).2 h3, by linarith, ?_, ?_, ?_, ?_⟩
  · have h5 : R / ℓ₁ ≤ Λ ^ k := by
      rw [div_le_iff₀ hℓ₁, hk2, hR]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h6 := log_le_log (rpow_pos_of_pos hΛ0 _) hp
    rw [log_exp, log_rpow hΛ0] at h6
    refine (log_le_log (by positivity) h5).trans ?_
    rw [log_rpow hΛ0]
    linarith
  · rw [hr2]
    have := mul_le_mul_of_nonneg_right h2 hR0.le
    linarith
  · refine le_of_sq_le_sq ?_ hr0
    rw [hr2]
    have h5 : ℓ₁ ^ 2 ≤ (2 * ℓ) ^ 2 := pow_le_pow_left₀ hℓ₁.le h2 2
    have h6 : ℓ * (2 * ℓ₁) ≤ ℓ * R := mul_le_mul_of_nonneg_left (by linarith) hℓ.le
    have h7 : ℓ * (4 * ℓ) ≤ ℓ * R := by
      refine mul_le_mul_of_nonneg_left ?_ hℓ.le
      have h8 : 100 * (2 * ℓ) ≤ Λ * (P * ℓ) := mul_le_mul hΛ (mul_le_mul_of_nonneg_right hP2 hℓ.le) (by positivity) hΛ0.le
      linarith
    linarith
  · refine le_of_sq_le_sq ?_ hR0.le
    rw [hr2, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hR0.le

/-- The two rates `κ` and `κ/2`. -/
theorem rate_of (I : Inputs c₁ D E J M Rmax) (hT : T ≤ Rmax) (hg : M.IsGoodRate J T (κ / 2)) {κ₁ : ℝ} (hκ₁ : κ₁ ∈ ({κ, κ / 2} : Set ℝ)) :
    Rate J M Rmax T κ₁ (M.farLength J T κ) (M.midLength J T κ) := by
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hκ : 0 < κ := by linarith [hg.rate_pos]
  obtain ⟨g1, g2, -⟩ := I.good T κ hT (.inr hg)
  obtain ⟨p1, p2, -⟩ := len_half_le I hT hg
  have hΛ := I.Λ_ge'
  have hΛ0 : 0 < J.Λ := by linarith
  have hexp : 4 ≤ exp (2 * J.Λ) := by linarith [add_one_le_exp (2 * J.Λ)]
  have hℓ4 : 4 * M.s₀ ≤ M.length (.ofReal T) κ := (mul_le_mul_of_nonneg_right hexp hs0.le).trans g1
  have hℓ0 : 0 < M.length (.ofReal T) κ := by linarith
  have hgood : M.IsGoodRate J T κ₁ ∨ M.IsGoodRate J T (κ₁ / 2) := by
    rcases hκ₁ with rfl | rfl
    · exact .inr hg
    · exact .inl hg
  have hκ₁0 : 0 < κ₁ := by rcases hκ₁ with rfl | rfl <;> linarith
  have q1 : M.length (.ofReal T) κ ≤ M.length (.ofReal T) κ₁ ∧ M.length (.ofReal T) κ₁ ≤ 2 * M.length (.ofReal T) κ := by
    rcases hκ₁ with h | h
    · rw [h]
      exact ⟨le_rfl, by linarith⟩
    · rw [h]
      exact ⟨p1, p2⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := lengths_scalar hΛ (by linarith [I.k_ge]) I.pow_le hℓ0 q1.1 q1.2 (R := M.farLength J T κ) (r := M.midLength J T κ) rfl rfl
  have hRT : M.farLength J T κ ≤ T := by
    calc J.Λ ^ J.k * M.length (.ofReal T) κ ≤ J.Λ ^ J.k * (J.Λ ^ (-J.k) * T) := by gcongr
      _ = T := by rw [← mul_assoc, ← rpow_add hΛ0, add_neg_cancel, rpow_zero, one_mul]
  have hT4 : ENNReal.ofReal (4 * M.s₀) ≤ .ofReal T := ENNReal.ofReal_le_ofReal (by linarith)
  have hsl := lengthSlopes M hM _ hT4 κ₁ hκ₁0
  exact ⟨hT, hgood, hκ₁0, by linarith, hRT, a1, a2, a3, a4, a5, a6, hsl.2.2.2.1, by rw [hsl.2.2.2.2.1, inv_inv], (I.good T κ₁ hT hgood).2.2⟩

/-- The length `ρ = tℓ` with `t = (s/ℓ)^{1/30}`. -/
structure Short (α ℓ s t ρ : ℝ) : Prop where
  t_eq : t = (s / ℓ) ^ (1 / 30 : ℝ)
  one_le : 1 ≤ t
  ρ_eq : ρ = t * ℓ
  pow_eq : t ^ 30 * ℓ = s
  len_le : ℓ ≤ ρ
  ρ_le : ρ ≤ s
  ratio : ρ / ℓ = t
  ratio' : ρ / s = t ^ (-29 : ℝ)
  /-- The exponent of line 7234: `6α - 29(3-α)/2 ≤ -10`. -/
  small : (ρ / ℓ) ^ (6 * α) * (ρ / s) ^ ((3 - α) / 2) ≤ t ^ (-10 : ℝ)

theorem exists_short {α ℓ s : ℝ} (hα : α ≤ 8 / 5) (hℓ : 0 < ℓ) (hs : ℓ ≤ s) : ∃ t ρ : ℝ, Short α ℓ s t ρ := by
  have h1 : 1 ≤ s / ℓ := (one_le_div hℓ).2 hs
  have h0 : 0 < s / ℓ := by linarith
  set t := (s / ℓ) ^ (1 / 30 : ℝ) with ht
  have ht1 : 1 ≤ t := one_le_rpow h1 (by norm_num)
  have ht0 : 0 < t := by linarith
  have hp : t ^ 30 = s / ℓ := by
    rw [ht, ← rpow_natCast, ← rpow_mul h0.le]
    norm_num
  have hp' : t ^ 30 * ℓ = s := by rw [hp, div_mul_cancel₀ _ hℓ.ne']
  have hr : t * ℓ / ℓ = t := mul_div_cancel_right₀ _ hℓ.ne'
  have hr' : t * ℓ / s = t ^ (-29 : ℝ) := by
    have h2 : t ^ (-29 : ℝ) = t ^ (1 : ℝ) / t ^ ((30 : ℕ) : ℝ) := by
      rw [← rpow_sub ht0]
      norm_num
    rw [← hp', mul_div_mul_right _ _ hℓ.ne', h2, rpow_one, rpow_natCast]
  refine ⟨t, t * ℓ, rfl, ht1, rfl, hp', by nlinarith, ?_, hr, hr', ?_⟩
  · rw [← hp']
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ ht1 (by norm_num)) hℓ.le
  · rw [hr, hr', ← rpow_mul ht0.le, ← rpow_add ht0]
    exact rpow_le_rpow_of_exponent_le ht1 (by linarith)

end Phi44Eps.Proofs.Sharp
