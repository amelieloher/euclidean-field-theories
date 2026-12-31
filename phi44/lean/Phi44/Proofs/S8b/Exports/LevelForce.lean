module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.ForceExpansion

/-!
# Projecting the force expansion

The corrected generator retains only the projected remainder. The
uncorrected generator gains the projected Wick-cube term. This is
Step 1 of Proposition 8.22, paper lines 2608–2612.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

private theorem perp_smul {N : ℕ} {μ : Measure (TorusField N)}
    {Y F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) (c : ℂ) :
    perpPart μ Y (c • F) = c • perpPart μ Y F := by
  have hh := exports_perpPart_add_smul hY (MemLp.zero : MemLp (0 : TorusField N → ℂ) 2 μ) hF c
  have hz : perpPart μ Y 0 = 0 := by
    funext x
    simp [perpPart, l2Inner]
  simpa only [zero_add, hz] using hh

/-- Uniform projected bounds for the two terms in the expansion imply
both projected generator bounds. -/
public theorem exports_projected_forces {b N : ℕ} [NeZero b] [NeZero N]
    (hAlias : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (m : ℕ) {ν t g : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (hg : g ∈ Set.Icc 0 1) (hCov : (refCov b m N ν t).PosDef)
    {H : TorusField N → ℝ} (hH : Differentiable ℝ H) (μ : Measure (TorusField N))
    (j : TorusSite N) (hY : MemLp (wave j) 2 μ) (hpos : 0 < sqNorm μ (wave j))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let R := expandRemainder b m N ν t g H
    let V := fun φ => ∑ y, waveCoeff j y * (sitePartial y R φ : ℂ)
    let W := wickCube b m N ν t j
    let G := generator H (wave j)
    MemLp V 2 μ → MemLp W 2 μ →
    sqNorm μ (perpPart μ (wave j) V) ≤ ENNReal.ofReal ((A * g ^ 2) ^ 2) →
    sqNorm μ (perpPart μ (wave j) W) ≤ ENNReal.ofReal (B ^ 2) →
    sqNorm μ (perpPart μ (wave j) (fun φ => G φ + ((ν ^ 2 * g : ℝ) : ℂ) * W φ)) ≤
      ENNReal.ofReal ((A * g ^ 2) ^ 2) ∧
    (sqNorm μ (perpPart μ (wave j) G)).toReal ≤ ((A + 4 * B) * g) ^ 2 := by
  intro R V W G hV hW hpV hpW
  let Y := wave j
  let a := (convSymbol (refCov b m N ν t) j)⁻¹
  let c : ℂ := (ν ^ 2 * g : ℝ)
  have he : G + c • W = (-a) • Y + (-1 : ℂ) • V := by
    funext φ
    change G φ + c * W φ = (-a) * Y φ + (-1) * V φ
    rw [show G φ + c * W φ = -a * Y φ - V φ from
      exports_generator_force_expansion hAlias hb ho hN m hν ht hCov g H hH j φ]
    ring
  have hp : perpPart μ Y (G + c • W) = -perpPart μ Y V := by
    rw [he, exports_perpPart_add_smul hY (hY.const_smul _) hV, perp_smul hY hY,
      exports_perpPart_self hY hpos]
    simp [Y]
  have hnorm_neg (F : TorusField N → ℂ) : sqNorm μ (-F) = sqNorm μ F := by
    simp only [sqNorm, Pi.neg_apply, enorm_neg]
  refine ⟨?_, ?_⟩
  · change sqNorm μ (perpPart μ Y (G + c • W)) ≤ _
    rw [hp, hnorm_neg]
    exact hpV
  · have hLpG' : MemLp (G + c • W) 2 μ := by
      rw [he]
      exact (hY.const_smul _).add (hV.const_smul _)
    have hG : MemLp G 2 μ := by
      rw [← add_sub_cancel_right G (c • W)]
      exact hLpG'.sub (hW.const_smul _)
    have heG : perpPart μ Y G = -perpPart μ Y V + (-c) • perpPart μ Y W := by
      rw [← add_sub_cancel_right G (c • W), sub_eq_add_neg, ← neg_smul,
        exports_perpPart_add_smul hY hLpG' hW, hp]
    have hPV := exports_memLp_perpPart hY hV
    have hPW := exports_memLp_perpPart hY hW
    have h₁ : lpNorm (perpPart μ Y V) 2 μ ≤ A * g ^ 2 := by
      rw [exports_sqNorm_eq_lpNorm_sq hPV, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hpV
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hpV
    have h₂ : lpNorm (perpPart μ Y W) 2 μ ≤ B := by
      rw [exports_sqNorm_eq_lpNorm_sq hPW, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hpW
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hB hpW
    have hcoef : ‖c‖ ≤ 4 * g := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hg.1)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hν.1, hν.2]) hg.1
    have hh : lpNorm (perpPart μ Y G) 2 μ ≤ (A + 4 * B) * g := by
      rw [heG]
      refine (lpNorm_add_le hPV.neg (by norm_num)).trans ?_
      rw [lpNorm_neg, lpNorm_const_smul, coe_nnnorm, norm_neg]
      have h := mul_le_mul hcoef h₂ lpNorm_nonneg (mul_nonneg (by norm_num) hg.1)
      have hg₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg.1 hg.2) hA
      rw [← pow_two] at hg₂
      nlinarith only [h, h₁, hg₂]
    rw [exports_sqNorm_eq_lpNorm_sq (exports_memLp_perpPart hY hG), ENNReal.toReal_ofReal (sq_nonneg _)]
    exact pow_le_pow_left₀ lpNorm_nonneg hh 2

end Phi44.Proofs
