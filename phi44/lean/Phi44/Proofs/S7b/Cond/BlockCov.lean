module

public import Phi44.Proofs.S7b.Cond.Norm
import Phi44.Proofs.S7b.Cond.Coarse
import Phi44.Proofs.S7b.Cond.Multiplier
import Phi44.Proofs.S7b.Cond.Covariance

/-! The covariance between one fine coordinate and a coarse observation
row, with the multipliers of paper line 1275. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Covariance of the fine coordinate and block observation with the
absolute spatial decay coefficient used in line 1275. -/
public theorem cond_cov_block (hInv : HSInverse.ExistsUnique.Stmt)
    (hHS : HelfferSjostrand.Covariance.Stmt)
    {V : TorusField (b * n) → ℝ} (p : TorusField n) {a K c₀ ζ : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hc : 0 ≤ c₀) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hb : Odd b)
    (hW : HasBoundedHigherDerivs (conditionalPotential b V p))
    (hH : HessianGE a (conditionalPotential b V p))
    (hP : IsProbabilityMeasure (conditionalLaw b V p))
    (hExp : ∀ r : ℝ, Integrable (fun z => Real.exp (r * ‖z‖)) (conditionalLaw b V p))
    (hForm : ∀ ρ : TorusField (b * n), IsMultiplier b c₀ ζ ρ → ∀ z v : TorusField (b * n),
      condNormFour (fun i => (ρ i)⁻¹ * v i) ^ 2 ≤
        K * ∑ i, ((ρ i)⁻¹ ^ 2 * v i) * ∑ j,
          sitePartial i (sitePartial j (conditionalPotential b V p)) z * v j)
    (x : TorusSite (b * n)) (y : TorusSite n) :
    MemLp (fun z : TorusField (b * n) => z x) 2 (conditionalLaw b V p) ∧
    MemLp (fun z => (blockAvg b n *ᵥ z) y) 2 (conditionalLaw b V p) ∧
    |covariance (fun z => (blockAvg b n *ᵥ z) y) (fun z => z x) (conditionalLaw b V p)| ≤
      (K * ((20000 : ℝ) ^ (3 / 4 : ℝ) * Real.exp c₀)) * (b : ℝ) ^ (-ζ) *
        Real.exp (-c₀ * torusDist x (scaleSite b y) / b) := by
  let : IsProbabilityMeasure (conditionalLaw b V p) := hP
  let ρ := condRadial b (-c₀) ζ x
  have hρ : IsMultiplier b c₀ ζ ρ :=
    condRadial_multiplier (by rw [abs_neg, abs_of_nonneg hc]) hζ₀ le_rfl x
  let T : TorusField (b * n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp (blockAvg b n).mulVecLin.toContinuousLinearMap
  let L : TorusField (b * n) →L[ℝ] ℝ := ContinuousLinearMap.proj x
  have hT : HasExpGradient (fun z => (blockAvg b n *ᵥ z) y) := cond_clm_expGradient T
  have hL : HasExpGradient (fun z : TorusField (b * n) => z x) := cond_clm_expGradient L
  obtain ⟨hl₁, hl₂, _, _, h⟩ := cond_covariance hInv hHS ha hK hW hH hP hExp ρ
    (fun i => (cond_multiplier_pos hρ i).ne') (hForm ρ hρ)
    (fun z => (blockAvg b n *ᵥ z) y) (fun z => z x) hT hL
  change _ ≤ K ^ 2 * (∫ z, _ ∂conditionalLaw b V p) * ∫ z, _ ∂conditionalLaw b V p at h
  simp only [cond_block_partial, cond_coord_partial, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at h
  refine ⟨hl₂, hl₁, ?_⟩
  have hrow := cond_block_norm hb hc hζ₁ x y
  have hcoord := cond_delta_norm (b := b) (-c₀) hζ₀ x
  let U := condNormDual (fun z => ρ z * blockAvg b n y z)
  let D := condNormDual (fun z => (ρ z)⁻¹ * (Pi.single x 1 : TorusField (b * n)) z)
  have hU : 0 ≤ U := by dsimp [U, condNormDual]; positivity
  have hD : 0 ≤ D := by dsimp [D, condNormDual]; positivity
  have h' : |covariance T L (conditionalLaw b V p)| ≤ K * U * D := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [sq_abs, mul_pow, mul_pow]
    exact h
  refine h'.trans ?_
  calc
    _ ≤ K * ((20000 : ℝ) ^ (3 / 4 : ℝ) * Real.exp c₀ *
        Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) * (b : ℝ) ^ (-ζ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrow hK.le) hcoord hD (by positivity)
    _ = _ := by ring

end Phi44.Proofs
