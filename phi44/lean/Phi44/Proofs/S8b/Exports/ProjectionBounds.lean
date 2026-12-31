module

public import Phi44.Defs.S8b.Waves
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Norm and pairing estimates for a wave projection

The projection operations in Proposition 8.22, paper lines 2608–2612,
2652–2656 and 2673–2677.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {N : ℕ} {μ : Measure (TorusField N)}
variable {Y F G : TorusField N → ℂ}

/-- The squared norm is the square of the norm in the Hilbert space. -/
public theorem exports_sqNorm_eq_lpNorm_sq (hF : MemLp F 2 μ) :
    sqNorm μ F = ENNReal.ofReal ((lpNorm F 2 μ) ^ 2) := by
  have he : eLpNorm F 2 μ = sqNorm μ F ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    · simp only [eLpNorm', sqNorm, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
    · exact hF.aestronglyMeasurable
  rw [← toReal_eLpNorm, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hF.eLpNorm_ne_top, he, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- The project pairing agrees with the inner product in the Hilbert space. -/
public theorem exports_l2Inner_toLp (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    ⟪hY.toLp Y, hF.toLp F⟫_ℂ = l2Inner μ Y F := by
  rw [L2.inner_def, l2Inner]
  apply integral_congr_ae
  filter_upwards [hY.coeFn_toLp, hF.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply']

/-- The wave projection preserves square integrability. -/
public theorem exports_memLp_perpPart (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    MemLp (perpPart μ Y F) 2 μ :=
  hF.sub (hY.const_smul (l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)))

private theorem exports_toLp_perpPart (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    (exports_memLp_perpPart hY hF).toLp (perpPart μ Y F) =
      hF.toLp F - (l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)) • hY.toLp Y := by
  rfl

/-- The residual is orthogonal to the projected wave. -/
public theorem exports_perpPart_orthogonal (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hpos : 0 < sqNorm μ Y) :
    l2Inner μ Y (perpPart μ Y F) = 0 := by
  have hy : 0 < (sqNorm μ Y).toReal := ENNReal.toReal_pos hpos.ne'
    (by rw [exports_sqNorm_eq_lpNorm_sq hY]; exact ENNReal.ofReal_ne_top)
  have he : ⟪hY.toLp Y, hY.toLp Y⟫_ℂ = ((sqNorm μ Y).toReal : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, exports_sqNorm_eq_lpNorm_sq hY,
      ENNReal.toReal_ofReal (sq_nonneg _), Lp.norm_toLp, ← toReal_eLpNorm]
    push_cast
    rfl
  rw [← exports_l2Inner_toLp hY (exports_memLp_perpPart hY hF),
    exports_toLp_perpPart hY hF, inner_sub_right, inner_smul_right,
    exports_l2Inner_toLp hY hF, he, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hy.ne'), sub_self]

/-- Subtracting the orthogonal projection minimizes the distance to
the span of the wave. -/
public theorem exports_perpPart_lpNorm_le_sub (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hpos : 0 < sqNorm μ Y) (c : ℂ) :
    lpNorm (perpPart μ Y F) 2 μ ≤ lpNorm (F - c • Y) 2 μ := by
  let y := hY.toLp Y
  let f := hF.toLp F
  let p := (exports_memLp_perpPart hY hF).toLp (perpPart μ Y F)
  let a := l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)
  have hp : p = f - a • y := exports_toLp_perpPart hY hF
  have hpy : ⟪p, y⟫_ℂ = 0 := by
    rw [← inner_conj_symm, exports_l2Inner_toLp hY (exports_memLp_perpPart hY hF),
      exports_perpPart_orthogonal hY hF hpos, map_zero]
  have hsplit : f - c • y = p + (a - c) • y := by rw [hp, sub_smul]; abel
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    p ((a - c) • y) (by rw [inner_smul_right, hpy, mul_zero])
  rw [← hsplit] at hs
  have hd : ‖p‖ ≤ ‖f - c • y‖ :=
    le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _)
      (by rw [pow_two, pow_two, hs]; exact le_add_of_nonneg_right (mul_self_nonneg _))
  rw [show f - c • y = (hF.sub (hY.const_smul c)).toLp (F - c • Y) from rfl] at hd
  simpa only [p, Lp.norm_toLp, toReal_eLpNorm] using hd

/-- The projection is linear on linear combinations of square-integrable
functions. -/
public theorem exports_perpPart_add_smul (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hG : MemLp G 2 μ) (c : ℂ) :
    perpPart μ Y (F + c • G) = perpPart μ Y F + c • perpPart μ Y G := by
  have he : l2Inner μ Y (F + c • G) = l2Inner μ Y F + c * l2Inner μ Y G := by
    rw [← exports_l2Inner_toLp hY (hF.add (hG.const_smul c)), MemLp.toLp_add hF (hG.const_smul c),
      MemLp.toLp_const_smul c hG, inner_add_right, inner_smul_right,
      exports_l2Inner_toLp hY hF, exports_l2Inner_toLp hY hG]
  funext x
  simp only [perpPart, he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
  ring

/-- A multiple of the wave itself has zero residual. -/
public theorem exports_perpPart_self (hY : MemLp Y 2 μ) (hpos : 0 < sqNorm μ Y) :
    perpPart μ Y Y = 0 := by
  have hy : 0 < (sqNorm μ Y).toReal := ENNReal.toReal_pos hpos.ne'
    (by rw [exports_sqNorm_eq_lpNorm_sq hY]; exact ENNReal.ofReal_ne_top)
  have hinner : l2Inner μ Y Y = ((sqNorm μ Y).toReal : ℂ) := by
    rw [← exports_l2Inner_toLp hY hY, inner_self_eq_norm_sq_to_K, exports_sqNorm_eq_lpNorm_sq hY,
      ENNReal.toReal_ofReal (sq_nonneg _), Lp.norm_toLp, ← toReal_eLpNorm]
    push_cast
    rfl
  funext x
  simp only [perpPart, hinner, div_self (Complex.ofReal_ne_zero.mpr hy.ne'), one_mul, sub_self,
    Pi.zero_apply]

end Phi44.Proofs
