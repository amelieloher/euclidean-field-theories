module

public import SigmaModel.Proofs.Mob.ProjectionGram.CellPath
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Deterministic polynomial bound on partial products, L5303 and L5324. -/

public section

namespace SigmaModel.MobProjectionGramAux

theorem scale_bound {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b b' m : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hbb : b ≤ b')
    (hm : m ≤ 1) (hsmall : 3 * c * mobEpsilon b ≤ 1 / 2) :
    0 ≤ Real.sqrt (b / b') / mobDenom ρ c b m ∧
      Real.sqrt (b / b') / mobDenom ρ c b m ≤ 2 := by
  have hden := (denom_bounds hρ (mul_nonneg hc (epsilon_pos hb).le) hm).1
  have hpos : 0 < mobDenom ρ c b m := by linarith
  have hratio : b / b' ≤ 1 := (div_le_one (hb.trans_le hbb)).mpr hbb
  have hs : Real.sqrt (b / b') ≤ 1 := by simpa using Real.sqrt_le_sqrt hratio
  exact ⟨by positivity, (div_le_iff₀ hpos).mpr (by linarith)⟩

theorem full_scale_bound {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b b' m γ E : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hbb : b ≤ b')
    (hm : m ≤ 1) (hsmall : 3 * c * mobEpsilon b ≤ 1 / 2)
    (hgap : γ * mobEpsilon b ≤ b' / b - 1)
    (hE : 1 ≤ E) (hE' : 6 * c ≤ E * γ) :
    Real.sqrt (b / b') / mobDenom ρ c b m ≤ (b' / b) ^ E := by
  let a := c * mobEpsilon b
  have ha : 0 ≤ a := mul_nonneg hc (epsilon_pos hb).le
  have hden : 1 - 3 * a ≤ mobDenom ρ c b m := by
    dsimp [a]
    convert (denom_bounds hρ ha hm).1 using 1; ring
  have hpos : 0 < mobDenom ρ c b m := by
    dsimp [a] at hden
    linarith
  have hratio : b / b' ≤ 1 := (div_le_one (hb.trans_le hbb)).mpr hbb
  have hs : Real.sqrt (b / b') ≤ 1 := by simpa using Real.sqrt_le_sqrt hratio
  have hsmall' : 3 * a ≤ 1 / 2 := by dsimp [a]; linarith
  have hprod : 1 ≤ (1 + 6 * a) * (1 - 3 * a) := by
    nlinarith only [mul_nonneg ha (show 0 ≤ 1 - 6 * a by linarith)]
  have hpow : 1 + E * (b' / b - 1) ≤ (b' / b) ^ E := by
    have ht := one_add_mul_self_le_rpow_one_add
      (s := b' / b - 1) (p := E) (by linarith [div_nonneg (hb.trans_le hbb).le hb.le]) hE
    rw [show 1 + (b' / b - 1) = b' / b by ring] at ht
    simpa only [mul_comm E] using ht
  calc
    _ ≤ 1 + 6 * a := by
      apply (div_le_iff₀ hpos).mpr
      exact hs.trans (hprod.trans (mul_le_mul_of_nonneg_left hden (by positivity)))
    _ ≤ 1 + E * (b' / b - 1) := by
      dsimp [a]
      have h₁ := mul_le_mul_of_nonneg_right hE' (epsilon_pos hb).le
      have h₂ := mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ E)
      nlinarith only [h₁, h₂]
    _ ≤ _ := hpow

theorem epsilon_sq {b : ℝ} (hb : 0 < b) :
    mobEpsilon b ^ 2 = b ^ (-(2/3 : ℝ)) := by
  unfold mobEpsilon
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  norm_num

theorem epsilon_cube {b : ℝ} (hb : 0 < b) :
    mobEpsilon b ^ 3 = b⁻¹ := by
  unfold mobEpsilon
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  norm_num
  exact Real.rpow_neg_one _

theorem epsilon_noise {b : ℝ} (hb : 0 < b) :
    mobEpsilon b * Real.sqrt (mobEpsilon b) = (Real.sqrt b)⁻¹ := by
  symm
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg (epsilon_pos hb).le (Real.sqrt_nonneg _))).mp
  rw [inv_pow, Real.sq_sqrt hb.le, mul_pow, Real.sq_sqrt (epsilon_pos hb).le,
    ← pow_succ, epsilon_cube hb]

end SigmaModel.MobProjectionGramAux
