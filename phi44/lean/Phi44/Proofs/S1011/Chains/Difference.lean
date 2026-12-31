module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Proofs.S1011.Chains.Contraction
import Phi44.Proofs.S1011.Chains.Covariance
import Phi44.Proofs.S1011.Chains.CovarianceEnvelope
import Phi44.Proofs.S1011.Chains.Factors
import Phi44.Proofs.S1011.Chains.Interpolation
import Phi44.Proofs.S1011.Chains.Envelope
import Phi44.Proofs.Foundations.Fnd.Cumul.TiltedMean

/-! The part of the one-step error due to replacing the conditional law
(paper lines 3496–3504). -/

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Difference of conditional means, integrated under a coarse law satisfying
the eighth exponential moment bound. -/
public theorem chains_condExp_change (hHS : HelfferSjostrand.Covariance.Stmt)
    (hInv : HSInverse.ExistsUnique.Stmt)
    {A B F : TorusField (b * n) → ℝ} {f : TorusSite (b * n) → TorusSite (b * n) → ℝ}
    (hf : IsStarBound F f) {a c ζ C D r q α CH : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hC : 0 < C) (hD : 0 ≤ D) (hr : 0 < r) (hq : 0 < q) (hα : 0 < α) (hCH : 0 ≤ CH)
    (hG : ContDiff ℝ 1 (fun φ => A φ - B φ))
    (hG₁ : DerivBound r 1 (fun φ => A φ - B φ) a)
    (hsmall : (32 * C + 8) * (b : ℝ) ^ (-ζ) * chainsCoarseMass c ≤ 1)
    (hVc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasBoundedHigherDerivs (fun φ => s * A φ + (1 - s) * B φ))
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : TorusField n,
      HessianGE α (conditionalPotential b (fun φ => s * A φ + (1 - s) * B φ) p))
    (hVlaw : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : TorusField n,
      let V := fun φ => s * A φ + (1 - s) * B φ
      HasGibbsDensity (conditionalPotential b V p) ∧
        ∀ t : ℝ, Integrable (fun φ => exp (t * ‖φ‖)) (conditionalLaw b V p))
    (hMean : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (p : TorusField n) (x : TorusSite (b * n)),
      let μ := conditionalLaw b (fun φ => s * A φ + (1 - s) * B φ) p
      |∫ φ, φ x ∂μ| ≤ 1 + C * (b : ℝ) ^ (-ζ) *
        ∑ y, exp (-c * torusDist x (scaleSite b y) / b) * |p y|)
    (hSub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (p : TorusField n) (x : TorusSite (b * n)) (t : ℝ),
      let μ := conditionalLaw b (fun φ => s * A φ + (1 - s) * B φ) p
      Integrable (fun φ => exp (t * (φ x - ∫ ψ, ψ x ∂μ))) μ ∧
        ∫ φ, exp (t * (φ x - ∫ ψ, ψ x ∂μ)) ∂μ ≤ exp (C * t ^ 2))
    (hTransfer : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : TorusField n,
      let V := fun φ => s * A φ + (1 - s) * B φ
      ∀ S u : TorusField (b * n) → (Fin 1 → TorusSite (b * n)) → ℝ,
      (∀ I, MemLp (fun φ => S φ I) 2 (conditionalLaw b V p)) →
      IsHSInverse (conditionalPotential b V p) S u →
      ∀ I : Fin 1 → TorusSite (b * n),
        eLpNorm (fun φ => u φ I) 2 (conditionalLaw b V p) ≤
          ENNReal.ofReal D * ∑ I' : Fin 1 → TorusSite (b * n),
            ENNReal.ofReal (exp (-q * ∑ j, torusDist (I j) (I' j))) *
              eLpNorm (fun φ => S φ I') 2 (conditionalLaw b V p))
    (μ : Measure (TorusField n))
    (hμ : ∀ x, (∫⁻ p, ENNReal.ofReal (exp (8 * |p x|)) ∂μ) ≤ ENNReal.ofReal CH)
    (hIA : Integrable (condExp b A F) μ) (hIB : Integrable (condExp b B F) μ) :
    let K := √(2 * exp (C * 8 ^ 2 + (32 * C + 8) + 4 * c))
    let Z := 2 * K ^ 2 * chainsCoarseMass (c / 2) ^ 2 * (coerciveExpMass q * coerciveExpMass r ^ 2)
    |(∫ p, condExp b A F p ∂μ) - ∫ p, condExp b B F p ∂μ| ≤ (D * CH * Z) * a * starSum f := by
  let V (s : ℝ) (φ : TorusField (b * n)) := s * A φ + (1 - s) * B φ
  let K := √(2 * exp (C * 8 ^ 2 + (32 * C + 8) + 4 * c))
  let Z := 2 * K ^ 2 * chainsCoarseMass (c / 2) ^ 2 * (coerciveExpMass q * coerciveExpMass r ^ 2)
  change |(∫ p, condExp b A F p ∂μ) - ∫ p, condExp b B F p ∂μ| ≤ _
  obtain ⟨g, hg, hmass, henv⟩ :=
    chains_covariance_envelope (b := b) (n := n) (K := K) (half_pos hc) hr hq f hf.2.1
  let G (φ : TorusField (b * n)) := A φ - B φ
  have hGexp := chains_star_exp_growth (chains_derivBound_star ha hG hG₁)
  have he (p s) : (fun φ => conditionalPotential b B p φ + s * G φ) = conditionalPotential b (V s) p := by
    funext φ
    unfold G V conditionalPotential
    ring
  have hB : HasBoundedHigherDerivs B := by
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using hVc 0 ⟨le_rfl, zero_le_one⟩
  have hW (p) : Continuous (conditionalPotential b B p) := by
    unfold conditionalPotential Matrix.mulVec dotProduct
    have hh := hB.contDiff.continuous
    fun_prop
  have hbound (p : TorusField n) :
      |condExp b A F p - condExp b B F p| ≤ D * a * ∑ u, g u * exp (4 * |p u|) := by
    have hChange := Chains.fixedMean_change tiltedMeanHasDerivWithinAtFamily
      (hW p) hGexp (chains_star_exp_growth hf)
      (fun s hs => by rw [he p s]; exact hVlaw s hs p)
      (C := D * a * ∑ u, g u * exp (4 * |p u|)) (fun s hs => by
        rw [he p s, covariance_comm]
        let U (z : TorusSite (b * n)) := K *
          ∑ u, exp (-(c / 2) * torusDist z (scaleSite b u) / b) * exp |p u / 4|
        have hU (z) := chains_conditional_exp_four hc hC hsmall (conditionalLaw b (V s) p) p
          (hMean s hs p) (hSub s hs p) z
        refine (chains_covariance_bound hHS hInv p ha hα hD (hVc s hs)
          (hH s hs p) hf hG hG₁ (hTransfer s hs p) U hU).trans ?_
        exact mul_le_mul_of_nonneg_left (henv p) (mul_nonneg hD ha))
    have hAeq : (fun φ => conditionalPotential b B p φ + G φ) = conditionalPotential b A p := by
      funext φ
      unfold G conditionalPotential
      ring
    rw [hAeq] at hChange
    exact hChange
  obtain ⟨hi, hI⟩ := chains_integral_coarse_weight hCH hμ hg
  rw [← integral_sub hIA hIB]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hIA.sub hIB).abs
    (hi.const_mul (D * a)) hbound).trans ?_)
  rw [integral_const_mul]
  calc
    _ ≤ D * a * (CH * ∑ u, g u) := mul_le_mul_of_nonneg_left hI (mul_nonneg hD ha)
    _ ≤ D * a * (CH * (Z * starSum f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hCH) (mul_nonneg hD ha)
    _ = _ := by ring

end Phi44.Proofs
