module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.GradientPairing
import Phi44.Proofs.S8b.Exports.WaveGenerator
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Comparing the linear and orthogonal projection coefficients

The generator pairing and gradient estimate give the correction to the
linear-jet coefficient in Proposition 8.22, paper lines 2673–2677.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {F : TorusField N → ℂ}

omit [NeZero N] in
private theorem exports_stats_pair {μ : Measure (TorusField N)} {Y G : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hG : MemLp G 2 μ) (hF : MemLp F 2 μ)
    (hp : 0 < sqNorm μ Y) (hg : l2Inner μ Y G = 1) :
    l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ) =
      l2Inner μ G F - l2Inner μ (perpPart μ Y G) (perpPart μ Y F) := by
  let v := (sqNorm μ Y).toReal
  let a := l2Inner μ Y F / (v : ℂ)
  let y := hY.toLp Y
  let f := hF.toLp F
  let g := hG.toLp G
  let u := (exports_memLp_perpPart hY hF).toLp (perpPart μ Y F)
  let w := (exports_memLp_perpPart hY hG).toLp (perpPart μ Y G)
  have he : f = u + a • y := by
    change f = f - a • y + a • y
    rw [sub_add_cancel]
  have hw : w = g - (1 / (v : ℂ)) • y := by
    change g - (l2Inner μ Y G / (v : ℂ)) • y = _
    rw [hg]
  have hgy : ⟪g, y⟫_ℂ = 1 := by
    rw [← inner_conj_symm, exports_l2Inner_toLp hY hG, hg, map_one]
  have hyu : ⟪y, u⟫_ℂ = 0 := by
    rw [exports_l2Inner_toLp hY (exports_memLp_perpPart hY hF), exports_perpPart_orthogonal hY hF hp]
  rw [← exports_l2Inner_toLp hG hF,
    ← exports_l2Inner_toLp (exports_memLp_perpPart hY hG) (exports_memLp_perpPart hY hF)]
  change a = ⟪g, f⟫_ℂ - ⟪w, u⟫_ℂ
  rw [he, hw, inner_sub_left, inner_add_right, inner_smul_right, inner_smul_left, hyu, hgy]
  simp

/-- Integration by parts bounds the difference between the linear-jet
coefficient and the orthogonal projection coefficient. -/
public theorem exports_projection_coefficient_bound
    (hH : Differentiable ℝ H) (hμ : HasGibbsDensity H) (j : TorusSite N)
    (hY : MemLp (wave j) 2 (gibbsLaw H)) (hF : MemLp F 2 (gibbsLaw H))
    (hFdiff : Differentiable ℝ F)
    (hS : ∀ x, MemLp (sitePartial x H) 2 (gibbsLaw H))
    (hGrad : ∀ x, MemLp (partialAt F x) 2 (gibbsLaw H)) :
    let μ := gibbsLaw H
    let Y := wave j
    let G := -generator H Y
    ‖l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)‖ ≤
      Real.sqrt (sqNormField μ (classicalGrad F)).toReal +
      lpNorm (perpPart μ Y G) 2 μ * lpNorm (perpPart μ Y F) 2 μ := by
  intro μ Y G
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hc : MemLp (fun φ => conj (F φ)) 2 μ :=
    hF.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (ae_of_all _ fun φ => (Complex.norm_conj (F φ)).symm)
  have hsc (x : TorusSite N) : MemLp (fun φ => (sitePartial x H φ : ℂ)) 2 μ := (hS x).ofReal
  have hG : MemLp G 2 μ := by
    have he : G = fun φ => ∑ x, (sitePartial x H φ : ℂ) * waveCoeff j x := by
      funext φ
      simp only [G, Y, Pi.neg_apply, exports_generator_wave, neg_neg]
    rw [he]
    exact memLp_finsetSum _ fun x _ => (hsc x).mul_const _
  have hp (x : TorusSite N) : partialAt Y x = fun _ => waveCoeff j x :=
    funext (exports_partialAt_wave j x)
  have ha (x : TorusSite N) : MemLp (partialAt Y x) 2 μ := by rw [hp]; exact memLp_const _
  have hfg : l2Inner μ F G = l2InnerField μ (classicalGrad F) (classicalGrad Y) := by
    refine exports_generator_pairing hH hμ hFdiff
      (fun x => by rw [hp]; exact differentiable_const _) ?_ ?_ ?_ ?_
    · intro x
      simp only [hp]
      exact (hc.integrable (by norm_num)).mul_const _
    · intro x
      simp only [hp]
      have hi := Complex.conjCLE.toContinuousLinearMap.integrable_comp
        ((hGrad x).integrable (by norm_num))
      exact hi.mul_const _
    · intro x
      simp only [hp, partialAt, fderiv_const_apply, zero_apply, mul_zero]
      exact integrable_zero _ _ _
    · intro x
      simp only [hp]
      exact hc.integrable_mul ((hsc x).mul_const _)
  have hgf : ‖l2Inner μ G F‖ = ‖l2Inner μ F G‖ := by
    rw [← exports_l2Inner_toLp hG hF, ← exports_l2Inner_toLp hF hG, ← inner_conj_symm, Complex.norm_conj]
  have hbound := exports_norm_l2InnerField_le hGrad ha
  change ‖l2InnerField μ (classicalGrad F) (classicalGrad Y)‖ ≤
    Real.sqrt (sqNormField μ (classicalGrad F)).toReal *
      Real.sqrt (sqNormField μ (classicalGrad Y)).toReal at hbound
  have h1 := exports_sqNormField_wave (μ := μ) j
  change sqNormField μ (classicalGrad Y) = 1 at h1
  rw [h1, ENNReal.toReal_one, Real.sqrt_one, mul_one] at hbound
  rw [exports_stats_pair hY hG hF (exports_sqNorm_wave_pos hμ j)
    (exports_wave_generator_pair H hH hμ j hY hS)]
  refine (norm_sub_le _ _).trans (add_le_add (by rw [hgf, hfg]; exact hbound) ?_)
  rw [← exports_l2Inner_toLp (exports_memLp_perpPart hY hG) (exports_memLp_perpPart hY hF),
    ← toReal_eLpNorm, ← toReal_eLpNorm, ← Lp.norm_toLp, ← Lp.norm_toLp]
  exact norm_inner_le_norm _ _

end Phi44.Proofs
