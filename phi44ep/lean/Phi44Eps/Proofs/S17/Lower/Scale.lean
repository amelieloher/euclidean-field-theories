module

public import Phi44Eps.Proofs.S17.Lower.Inputs
import Phi44Eps.Proofs.S17.Lower.Envelope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The lengths of a pair

Paper `paper/phi44eps.tex`, Steps 1 and 2, lines 6969–7004. `Ctx` collects the hypotheses of Proposition 17.1 for one model, with `Λ` large and `δ`, `ḡ` small. The claim at the length `s` is `Claim`. A pair of the size
`2^j` and the distance `2^m R` has the parameter `D = 2^j 2^m Λ_s`, and it is observed at the length `ρ = t ℓ'` with `t = D^{N₁}` and `ℓ' = min(ℓ, D^{-N₂} s)`. `Scale` contains what is used of these lengths (e.junc.gaps), and
`exists_scale` gives them for a regular pair. The paper has two parameters `t = (2^mΛ_s)^{C₁}` and `2^jt`; one parameter `D` is enough.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.Lower

variable {c₁ C₀ A Rmax T R κ s : ℝ} {C : Consts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N}

theorem alpha_mem (hM : M.IsAdmissible) : 3 / 2 ≤ M.α ∧ M.α ≤ 8 / 5 := by
  have h1 := hM.ε_nonneg
  have h2 := hM.ε_le
  rw [ObsModel.α, alphaExp]
  constructor <;> linarith

/-- The hypotheses of Proposition 17.1 for one model. The number `A` is large, depending on `c₁`, `C` and `C₀`. -/
structure Ctx (c₁ C₀ A : ℝ) (C : Consts) (J : JunctionConstants) (M : ObsModel) (Rmax T R κ : ℝ) (b : M.Fld) : Prop where
  inputs : Inputs c₁ C J M Rmax
  cpos : C.Pos
  c₁_pos : 0 < c₁
  c₁_le : c₁ ≤ 1 / 8
  one_le_C₀ : 1 ≤ C₀
  le_R : 4 * M.s₀ ≤ R
  R_le : R ≤ T
  T_le : T ≤ Rmax
  hyp : M.LowerJunctionHyp J C₀ T R κ
  b_nonneg : 0 ≤ b
  Λ_ge : A ≤ J.Λ
  gbar_pos : 0 < J.gbar
  gbar_le : A * J.gbar ≤ J.slope
  slope_pos : 0 < J.slope
  slope_le : A * J.slope ≤ 1
  slope_mul_le : J.slope * J.Λ ≤ 1
  slope_sq_le : J.slope * J.Λ ^ 2 ≤ 1

/-- `s̄ = min(s, ℓ)`. -/
@[expose] noncomputable def sbar (M : ObsModel) (T κ s : ℝ) : ℝ := min s (M.length (.ofReal T) κ)

/-- `Λ_s = Λ² + log(R/s̄)`. -/
@[expose] noncomputable def logScale (J : JunctionConstants) (M : ObsModel) (T R κ s : ℝ) : ℝ := J.Λ ^ 2 + Real.log (R / sbar M T κ s)

/-- `a̲_T(s̄)`. -/
@[expose] noncomputable def envAt (J : JunctionConstants) (M : ObsModel) (T κ s : ℝ) : ℝ := M.slopeEnv J.slope T (sbar M T κ s)

/-- `ℬ_s² = |b|_κ²/(a a̲_T(s̄))`. -/
@[expose] noncomputable def bSq (c₁ : ℝ) (J : JunctionConstants) (M : ObsModel) (T R : ℝ) (h : M.Fld) (κ : ℝ) (x₀ : TorusSite M.N) (b : M.Fld) (s : ℝ) : ℝ :=
  M.rateNormSq c₁ T R h κ x₀ b / (M.invMob (.ofReal T) κ * envAt J M T κ s)

/-- `𝒬_s²`. -/
@[expose] noncomputable def gradSq (M : ObsModel) (R : ℝ) (h : M.Fld) (κ : ℝ) (x₀ : TorusSite M.N) (b : M.Fld) (s : ℝ) : ℝ≥0∞ :=
  M.weightedGradSq s (.ofReal R) h (fun k => M.size s x₀ k ^ (1 / 2 : ℝ)) (M.slowGrad (.ofReal R) h κ b)

/-- The claim (e.junc.lower) at the length `s`: `𝒬_s² ≤ Λ_s^{12} ℬ_s²`. -/
@[expose] def Claim (c₁ : ℝ) (J : JunctionConstants) (M : ObsModel) (T R : ℝ) (h : M.Fld) (κ : ℝ) (x₀ : TorusSite M.N) (b : M.Fld) (s : ℝ) : Prop :=
  gradSq M R h κ x₀ b s ≤ .ofReal (logScale J M T R κ s ^ 12 * bSq c₁ J M T R h κ x₀ b s)

/-- The lengths `ℓ' ≤ ρ` for a pair with the parameter `D`. -/
structure Scale (N₁ N₂ : ℕ) (M : ObsModel) (T κ s D ℓ' ρ : ℝ) : Prop where
  le_len : 4 * M.s₀ ≤ ℓ'
  len_le : ℓ' ≤ M.length (.ofReal T) κ
  len_le_sbar : ℓ' ≤ sbar M T κ s
  ρ_eq : ρ = D ^ N₁ * ℓ'
  ρ_lt : ρ < s
  ratio : sbar M T κ s ≤ D ^ N₂ * ℓ'
  sqrt_le : √(sbar M T κ s / (4 * M.s₀)) ≤ ℓ' / (4 * M.s₀)
  size_le : (ρ / ℓ') ^ (6 * M.α) * (ρ / s) ^ ((3 - M.α) / 2) * (8 * D) ≤ 1

/-- (e.junc.gaps) for a regular pair, `D^{2N₂} ≤ s̄/(4s₀)`. -/
theorem exists_scale (hM : M.IsAdmissible) (hs : 4 * M.s₀ ≤ s) (hℓ : 4 * M.s₀ ≤ M.length (.ofReal T) κ) {N₁ N₂ : ℕ} (hN : 21 * N₁ + 8 ≤ N₂) {D : ℝ} (hD : 2 ≤ D)
    (hP : D ^ (2 * N₂) ≤ sbar M T κ s / (4 * M.s₀)) : ∃ ℓ' ρ : ℝ, Scale N₁ N₂ M T κ s D ℓ' ρ := by
  have h0 : 0 < 4 * M.s₀ := by linarith [hM.s₀_pos]
  obtain ⟨hα1, hα2⟩ := alpha_mem hM
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < sbar M T κ s := lt_min hs0 (by linarith)
  have p2 : 0 < D ^ N₂ := pow_pos hD0 _
  have p1 : 1 ≤ D ^ N₁ := one_le_pow₀ hD1
  set ℓ' := min (M.length (.ofReal T) κ) (s / D ^ N₂) with hℓ'
  have hℓ0 : 0 < ℓ' := lt_min (by linarith) (by positivity)
  have hsℓ : ℓ' ≤ s / D ^ N₂ := min_le_right _ _
  have hle : ℓ' ≤ sbar M T κ s := le_min (hsℓ.trans (div_le_self hs0.le (one_le_pow₀ hD1))) (min_le_left _ _)
  have hratio : sbar M T κ s ≤ D ^ N₂ * ℓ' := by
    rcases min_choice (M.length (.ofReal T) κ) (s / D ^ N₂) with h1 | h1
    · rw [hℓ', h1]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hD1))
    · rw [hℓ', h1, mul_div_cancel₀ _ p2.ne']
      exact min_le_left _ _
  have hsq : √(sbar M T κ s / (4 * M.s₀)) ≤ ℓ' / (4 * M.s₀) := by
    set P := sbar M T κ s / (4 * M.s₀) with hPd
    have hP0 : 0 < P := by positivity
    have h1 : D ^ N₂ ≤ √P := Real.le_sqrt_of_sq_le (by rwa [← pow_mul, mul_comm])
    have h2 : P ≤ √P * (ℓ' / (4 * M.s₀)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
      rw [hPd, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hratio h0.le
    nlinarith [Real.mul_self_sqrt hP0.le, Real.sqrt_pos.2 hP0]
  have hq1 : 1 ≤ √(sbar M T κ s / (4 * M.s₀)) := by
    rw [Real.one_le_sqrt]
    exact (one_le_pow₀ hD1).trans hP
  have h4 : 4 * M.s₀ ≤ ℓ' := (one_le_div h0).1 (hq1.trans hsq)
  -- the ratio `ρ/s`
  have hq : D ^ N₁ * ℓ' / s ≤ D ^ N₁ / D ^ N₂ := by
    rw [div_le_div_iff₀ hs0 p2]
    have := (le_div_iff₀ p2).1 hsℓ
    nlinarith
  have hq2 : D ^ N₁ / D ^ N₂ ≤ ((8 * D * D ^ (10 * N₁))⁻¹) ^ 2 := by
    rw [div_le_iff₀ p2, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have h64 : (64 : ℝ) ≤ D ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hD 6
    calc D ^ N₁ * (8 * D * D ^ (10 * N₁)) ^ 2 = 64 * D ^ (21 * N₁ + 2) := by ring
      _ ≤ D ^ 6 * D ^ (21 * N₁ + 2) := mul_le_mul_of_nonneg_right h64 (by positivity)
      _ = D ^ (21 * N₁ + 8) := by ring
      _ ≤ D ^ N₂ := pow_le_pow_right₀ hD1 hN
  have hw : 0 < 8 * D * D ^ (10 * N₁) := by positivity
  have hw1 : (8 * D * D ^ (10 * N₁))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [one_le_pow₀ (n := 10 * N₁) hD1])
  have hr0 : 0 < D ^ N₁ * ℓ' / s := by positivity
  have hr1 : D ^ N₁ * ℓ' / s < 1 := (hq.trans hq2).trans_lt (pow_lt_one₀ (inv_pos.2 hw).le hw1 two_ne_zero)
  refine ⟨ℓ', D ^ N₁ * ℓ', h4, min_le_left _ _, hle, rfl, (div_lt_one hs0).1 hr1, hratio, hsq, ?_⟩
  have e1 : (D ^ N₁ * ℓ' / ℓ') ^ (6 * M.α) ≤ D ^ (10 * N₁) := by
    rw [mul_div_cancel_right₀ _ hℓ0.ne']
    calc (D ^ N₁) ^ (6 * M.α) ≤ (D ^ N₁) ^ ((10 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le p1 (by push_cast; linarith)
      _ = _ := by rw [Real.rpow_natCast, ← pow_mul, mul_comm]
  have e2 : (D ^ N₁ * ℓ' / s) ^ ((3 - M.α) / 2) ≤ (8 * D * D ^ (10 * N₁))⁻¹ := by
    calc _ ≤ (D ^ N₁ * ℓ' / s) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
      _ ≤ (((8 * D * D ^ (10 * N₁))⁻¹) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hr0.le (hq.trans hq2) (by norm_num)
      _ = _ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (inv_pos.2 hw).le]
  calc _ ≤ D ^ (10 * N₁) * (8 * D * D ^ (10 * N₁))⁻¹ * (8 * D) := mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (Real.rpow_nonneg hr0.le _) (by positivity)) (by positivity)
    _ = 1 := by field_simp

end Phi44Eps.Proofs.Lower
