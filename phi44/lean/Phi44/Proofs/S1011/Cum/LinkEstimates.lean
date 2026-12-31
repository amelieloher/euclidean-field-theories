module

public import Phi44.Proofs.S1011.Cum.ForcingAtLevel
public import Phi44.Proofs.S1011.Cum.LinkRegularity
import Phi44.Proofs.S1011.Chains.Star

/-!
# Forcing and tower data from the star estimates at one link

The conditional estimates in Lemma 11.1 and the marginal comparison of
Lemma 11.3 supply the integrability and errors at paper lines 3710–3735.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.Cum

variable {b N i : ℕ} [NeZero b] [NeZero N] {a : AdmConstants} {ε : ℝ}

theorem wick_link_star_estimates (μ η μref : Measure (TorusField N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (A B V F : TorusField (b * N) → ℝ)
    (hA : IsMixture a b i (b * N) ε A) (hB : IsMixture a b i (b * N) ε B)
    (hV : IsMixture a b i (b * N) ε V)
    (hAe : ∀ x, A (-x) = A x) (hBe : ∀ x, B (-x) = B x) (hVe : ∀ x, V (-x) = V x)
    {f : TorusSite (b * N) → TorusSite (b * N) → ℝ} (hF : IsStarBound F f)
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ U, IsMixture a b i (b * N) ε U →
      HasBoundedHigherDerivs U ∧ ∀ z, HessianGE c (conditionalPotential b U z))
    {D E M K α β T q Θ : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let ρ := a.ϱ' / 4
    let H := fun x => A x - B x
    let G := fun x => B x - V x
    let cov (U P : TorusField (b * N) → ℝ) (z : TorusField N) := covariance F P (conditionalLaw b U z)
    DerivBound ρ 1 H D → DerivBound ρ 2 H D →
    DerivBound ρ 1 G E → DerivBound ρ 2 G E →
    (∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂μ) ≤ ENNReal.ofReal M) →
    (∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂η) ≤ ENNReal.ofReal M) →
    (∀ U, IsMixture a b i (b * N) ε U → (∀ x, U (-x) = U x) →
      ∃ f₁, IsStarBound (condExp b U F) f₁) →
    (∀ U, IsMixture a b i (b * N) ε U → (∀ x, U (-x) = U x) →
      ∀ P : TorusField (b * N) → ℝ, ∀ e : ℝ, 0 ≤ e →
        Differentiable ℝ P → Differentiable ℝ (fderiv ℝ P) →
        DerivBound ρ 1 P e → DerivBound ρ 2 P e →
        ∃ f₁, IsStarBound (cov U P) f₁ ∧ starSum f₁ ≤ K * e) →
    (∀ U, IsMixture a b i (b * N) ε U → (∀ x, U (-x) = U x) →
      ∀ P : TorusField (b * N) → ℝ, Differentiable ℝ P → Differentiable ℝ (fderiv ℝ P) →
        DerivBound ρ 1 P (E + D) → DerivBound ρ 2 P (E + D) →
        (∫⁻ z, ENNReal.ofReal |jointCumulant
          (conditionalLaw b U z) ![F, H, P]| ∂μ) ≤ ENNReal.ofReal (K * D * (E + D))) →
    (∀ (U : TorusField N → ℝ) f₁, IsStarBound U f₁ →
      Integrable U μ ∧ Integrable U η ∧ |(∫ z, U z ∂μ) - ∫ z, U z ∂η| ≤ α * starSum f₁) →
    (∀ (U : TorusField N → ℝ) f₁, IsStarBound U f₁ →
      Integrable U μ ∧ |(∫ z, U z ∂μ) - ∫ z, U z ∂μref| ≤ β * starSum f₁) →
    |(∫ z, cov V H z ∂μref) - 6 * q * Θ| ≤ T →
    let PA := condExp b A F
    let PB := condExp b B F
    let P := condExp b V F
    let R := (∫ z, PA z - PB z ∂μ) + ((∫ z, PB z - P z ∂μ) - ∫ z, PB z - P z ∂η)
    Measurable PA ∧ Measurable PB ∧ Integrable PA μ ∧ Integrable PB μ ∧ Integrable PB η ∧
      |R + 6 * q * Θ| ≤ K * D * (E + D) + α * (K * E) + β * (K * D) + T := by
  intro ρ H G cov hH₁ hH₂ hG₁ hG₂ hμ hη hCond hCov hCum hRough hGauss hRef PA PB P R
  have ha := (hco A hA).1
  have hb := (hco B hB).1
  have hv := (hco V hV).1
  have hHd := energy_difference_expGrowth ha hb
  have hGd := energy_difference_expGrowth hb hv
  obtain ⟨fV, hfV, hfVD⟩ := hCov V hV hVe H D hD
    (hHd.1.differentiable (by simp))
    ((hHd.1.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) hH₁ hH₂
  obtain ⟨hVint, hVcmp⟩ := hGauss _ fV hfV
  obtain ⟨fA, hfA⟩ := hCond A hA hAe
  obtain ⟨fB, hfB⟩ := hCond B hB hBe
  refine ⟨hfA.1.continuous.measurable, hfB.1.continuous.measurable, ?_, ?_, ?_, ?_⟩
  · exact (Phi44.Proofs.chains_star_integral hμ hfA).1
  · exact (Phi44.Proofs.chains_star_integral hμ hfB).1
  · exact (Phi44.Proofs.chains_star_integral hη hfB).1
  · exact (forcing_from_chain_estimates μ η μref A B V F ha.contDiff hb.contDiff hv.contDiff
      hA hB hV hAe hBe hVe (star_hasExpGrowth hF) (expGrowth_of_derivs hHd) (expGrowth_of_derivs hGd)
      hc (fun U hU => (hco U hU).2) hD hE hM hK hH₁ hH₂ hG₁ hG₂ hμ hη
      (fun U hU hUe => hCov U hU hUe G E hE (hGd.1.differentiable (by simp))
        ((hGd.1.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) hG₁ hG₂)
      hCum (fun U f₁ hf hsum => by
        obtain ⟨h₁, h₂, hcmp⟩ := hRough U f₁ hf
        exact ⟨h₁, h₂, hcmp.trans (mul_le_mul_of_nonneg_left hsum hα)⟩)
      hVint (hVcmp.trans (mul_le_mul_of_nonneg_left hfVD hβ)) hRef).2.2.2

end Phi44.Proofs.Cum
