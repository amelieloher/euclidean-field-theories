module

public import Phi44Eps.Proofs.S17.Lower.Scale
public import Phi44Eps.Proofs.S17.Lower.Gradient
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S17.Lower.Envelope
import Phi44Eps.Proofs.S17.Lower.Terms

/-!
# First consequences of the hypotheses of the lower junction

Paper `paper/phi44eps.tex`, lines 6879–6895 and Step 1. For `ℬ² = |b|_κ²/(a a̲)`: `𝒟_{R,h}(U_b) ≤ a̲ ℬ²` (e.junc.energy), `|b|_*² ≤ a a̲ ℬ²`, `1 ≤ a̲ ≤ a` and `a̲ ≤ C 𝒫^{Cḡ}` (e.junc.static).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower.Ctx

variable {c₁ C₀ A Rmax T R κ s : ℝ} {C : Consts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N}

section Lengths

variable (cx : Ctx c₁ C₀ A C J M Rmax T R κ b)

include cx

theorem adm : M.IsAdmissible := cx.inputs.adm

theorem s₀_pos : 0 < M.s₀ := cx.adm.s₀_pos

theorem κ_pos : 0 < κ := cx.hyp.rate_pos

theorem le_T : 4 * M.s₀ ≤ T := cx.le_R.trans cx.R_le

theorem R_pos : 0 < R := by linarith [cx.le_R, cx.s₀_pos]

theorem le_sbar (hs : 4 * M.s₀ ≤ s) : 4 * M.s₀ ≤ sbar M T κ s := le_min hs cx.hyp.le_length

theorem sbar_pos (hs : 4 * M.s₀ ≤ s) : 0 < sbar M T κ s := by linarith [cx.le_sbar hs, cx.s₀_pos]

theorem one_le_a : 1 ≤ M.invMob (.ofReal T) κ := (rate_facts cx.adm cx.le_T cx.κ_pos cx.hyp.le_length).1

theorem a_mul : M.invMob (.ofReal T) κ * κ * M.length (.ofReal T) κ ^ M.α = 1 := (rate_facts cx.adm cx.le_T cx.κ_pos cx.hyp.le_length).2.1

theorem κ_le : κ ≤ M.θ := (rate_facts cx.adm cx.le_T cx.κ_pos cx.hyp.le_length).2.2

theorem len_pos : 0 < M.length (.ofReal T) κ := by linarith [cx.hyp.le_length, cx.s₀_pos]

/-- `1 ≤ a̲_T(s̄)`. -/
theorem one_le_env (hs : 4 * M.s₀ ≤ s) : 1 ≤ envAt J M T κ s := Lower.one_le_env cx.adm cx.le_T cx.κ_pos cx.slope_pos.le (cx.le_sbar hs) (min_le_right _ _)

/-- `a̲_T(s̄) ≤ a`. -/
theorem env_le_a (hs : 4 * M.s₀ ≤ s) : envAt J M T κ s ≤ M.invMob (.ofReal T) κ := by
  refine (env_le_invMobAt cx.adm cx.le_T cx.κ_pos (cx.le_sbar hs) (min_le_right _ _)).trans ?_
  rw [← invMobAt_length cx.adm cx.le_T cx.κ_pos]
  exact invMobAt_mono cx.adm cx.le_T cx.κ_pos (cx.sbar_pos hs) (min_le_right _ _) le_rfl

theorem aE_pos (hs : 4 * M.s₀ ≤ s) : 0 < M.invMob (.ofReal T) κ * envAt J M T κ s := mul_pos (by linarith [cx.one_le_a]) (by linarith [cx.one_le_env hs])

theorem growth_mul_le (hA : 32 * C.growth ≤ A) : C.growth * J.gbar ≤ 1 / 32 * J.slope := by
  nlinarith [cx.gbar_pos, cx.gbar_le]

theorem slope_le_one (hA1 : 1 ≤ A) : J.slope ≤ 1 := by nlinarith [cx.slope_pos, cx.slope_le]

/-- `a̲_T(s̄) ≤ C 𝒫^e` for `C ḡ ≤ e` (e.junc.nogain). -/
theorem env_le_rpow_of_le (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) {e : ℝ} (he : C.growth * J.gbar ≤ e) :
    envAt J M T κ s ≤ C₀ * C.growth * C.start * (sbar M T κ s / (4 * M.s₀)) ^ e := by
  have h0 := cx.s₀_pos
  have h1 := env_le_invMobAt (δ := J.slope) cx.adm cx.le_T cx.κ_pos (cx.le_sbar hs) (min_le_right _ _)
  have h2 := invMobAt_le_rpow cx.cpos cx.inputs (zero_le_one.trans cx.one_le_C₀) cx.le_R cx.R_le cx.T_le cx.hyp (cx.le_sbar hs) (min_le_right _ _)
  have h5 : sbar M T κ s ≤ R := (min_le_left _ _).trans hsR
  rw [min_eq_left h5] at h2
  have h3 : 1 ≤ sbar M T κ s / (4 * M.s₀) := (one_le_div (by linarith)).2 (cx.le_sbar hs)
  have h4 : (sbar M T κ s / (4 * M.s₀)) ^ (C.growth * J.gbar) ≤ (sbar M T κ s / (4 * M.s₀)) ^ e := Real.rpow_le_rpow_of_exponent_le h3 he
  have p1 := cx.cpos.growth
  have p2 := cx.cpos.start
  have p3 : 0 < C₀ := by linarith [cx.one_le_C₀]
  calc _ ≤ _ := h1.trans h2
    _ ≤ C₀ * (C.growth * (sbar M T κ s / (4 * M.s₀)) ^ e) * C.start := by gcongr
    _ = _ := by ring

theorem env_le_rpow (hA : 32 * C.growth ≤ A) (hA1 : 1 ≤ A) (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) :
    envAt J M T κ s ≤ C₀ * C.growth * C.start * (sbar M T κ s / (4 * M.s₀)) ^ (1 / 32 : ℝ) :=
  cx.env_le_rpow_of_le hs hsR (by linarith [cx.growth_mul_le hA, cx.slope_le_one hA1])

/-! ### The logarithm -/

omit cx in
theorem sbar_le (hsR : s ≤ R) : sbar M T κ s ≤ R := (min_le_left _ _).trans hsR

theorem Λ_sq_le (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) : J.Λ ^ 2 ≤ logScale J M T R κ s :=
  le_add_of_nonneg_right (Real.log_nonneg ((one_le_div (cx.sbar_pos hs)).2 (sbar_le hsR)))

theorem ratio_le_exp (hs : 4 * M.s₀ ≤ s) : R / sbar M T κ s ≤ Real.exp (logScale J M T R κ s) := by
  have h1 : 0 < R / sbar M T κ s := div_pos cx.R_pos (cx.sbar_pos hs)
  rw [← Real.log_le_iff_le_exp h1]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem Λ_le (hA1 : 1 ≤ A) (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) : J.Λ ≤ logScale J M T R κ s := by
  nlinarith [cx.Λ_sq_le hs hsR, cx.Λ_ge]

/-! ### The norm of `b` -/

omit cx in
theorem starNormSq_nonneg : 0 ≤ starNormSq (c₁ / 8) R x₀ b := Finset.sum_nonneg fun x _ => by positivity

omit cx in
theorem rateNormSq_nonneg : 0 ≤ M.rateNormSq c₁ T R h κ x₀ b := starNormSq_nonneg.trans (le_max_left _ _)

theorem bSq_nonneg (hs : 4 * M.s₀ ≤ s) : 0 ≤ bSq c₁ J M T R h κ x₀ b s := div_nonneg rateNormSq_nonneg (cx.aE_pos hs).le

/-- `|b|_κ² = a a̲ ℬ²`. -/
theorem rateNormSq_eq (hs : 4 * M.s₀ ≤ s) : M.rateNormSq c₁ T R h κ x₀ b = M.invMob (.ofReal T) κ * envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s :=
  (mul_div_cancel₀ _ (cx.aE_pos hs).ne').symm

theorem starNormSq_le (hs : 4 * M.s₀ ≤ s) : starNormSq (c₁ / 8) R x₀ b ≤ M.invMob (.ofReal T) κ * envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s :=
  (le_max_left _ _).trans_eq (cx.rateNormSq_eq hs)

theorem response_le : M.response (.ofReal R) h κ b b ≤ M.length (.ofReal T) κ ^ M.α * M.rateNormSq c₁ T R h κ x₀ b := by
  have h1 : M.response (.ofReal R) h κ b b / M.length (.ofReal T) κ ^ M.α ≤ M.rateNormSq c₁ T R h κ x₀ b := le_max_right _ _
  rwa [div_le_iff₀' (Real.rpow_pos_of_pos cx.len_pos _)] at h1

theorem isBase : M.IsBase (.ofReal R) h := (FastPart.isLongBase cx.adm cx.le_R h).base

/-- `κ² Γ_κ[b] ≤ a̲ ℬ²` divided by `ℓ^α`: `κ Γ_κ[b] ≤ a̲ ℬ²`. -/
theorem κ_mul_response_le (hs : 4 * M.s₀ ≤ s) : κ * M.response (.ofReal R) h κ b b ≤ envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s := by
  have h1 := mul_le_mul_of_nonneg_left (cx.response_le (h := h) (x₀ := x₀)) cx.κ_pos.le
  rw [cx.rateNormSq_eq hs] at h1
  refine h1.trans_eq ?_
  linear_combination (envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s) * cx.a_mul

/-- (e.junc.energy): `𝒟_{R,h}(U_b) ≤ a̲ ℬ²`. -/
theorem slowEnergy_le (hs : 4 * M.s₀ ≤ s) : slowEnergy M R h κ b ≤ envAt J M T κ s * bSq c₁ J M T R h κ x₀ b s :=
  (slowPartForm M cx.adm (.ofReal R) h cx.isBase κ cx.κ_pos b).2.2.2.2.2.2.2.2.trans (cx.κ_mul_response_le hs)

theorem slowEnergy_nonneg : 0 ≤ slowEnergy M R h κ b := energy_nonneg cx.adm cx.isBase _

/-- `ℬ_{s'}² ≤ (s̄/s̄')^δ ℬ_s²` for `s' ≤ s` (e.junc.env). -/
theorem bSq_le {s' : ℝ} (hs' : 4 * M.s₀ ≤ s') (hss : s' ≤ s) : bSq c₁ J M T R h κ x₀ b s' ≤ (sbar M T κ s / sbar M T κ s') ^ J.slope * bSq c₁ J M T R h κ x₀ b s := by
  have hs := hs'.trans hss
  have h1 := env_step (δ := J.slope) cx.adm cx.le_T cx.κ_pos (cx.le_sbar hs') (min_le_min_right _ hss : sbar M T κ s' ≤ sbar M T κ s) (min_le_right _ _)
  have p1 := cx.aE_pos hs
  have p2 := cx.aE_pos hs'
  have pa : 0 < M.invMob (.ofReal T) κ := by linarith [cx.one_le_a]
  have hN : 0 ≤ M.rateNormSq c₁ T R h κ x₀ b := rateNormSq_nonneg
  rw [bSq, bSq, ← mul_div_assoc, div_le_div_iff₀ p2 p1]
  have h2 : M.invMob (.ofReal T) κ * envAt J M T κ s ≤ (sbar M T κ s / sbar M T κ s') ^ J.slope * (M.invMob (.ofReal T) κ * envAt J M T κ s') := by
    calc _ ≤ M.invMob (.ofReal T) κ * ((sbar M T κ s / sbar M T κ s') ^ J.slope * envAt J M T κ s') := mul_le_mul_of_nonneg_left h1 pa.le
      _ = _ := by ring
  calc _ ≤ M.rateNormSq c₁ T R h κ x₀ b * ((sbar M T κ s / sbar M T κ s') ^ J.slope * (M.invMob (.ofReal T) κ * envAt J M T κ s')) := mul_le_mul_of_nonneg_left h2 hN
    _ = _ := by ring

end Lengths

end Phi44Eps.Proofs.Lower.Ctx
