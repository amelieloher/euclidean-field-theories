module

public import Phi44.Proofs.P1.W2.FlowGap
public import Phi44.Defs.P1.Continuum
public import Phi44.Proofs.P1.W2.QuadraticFourier
import Phi44.Proofs.P1.W2.BumpFourier
import Phi44.Proofs.P1.W2.AnnulusIntegral

/-! The variance excess on each nonnegative bump before replacing the
rescaled lattice free field by the continuum field (paper lines 3413–3421). -/

public noncomputable section

open MeasureTheory

namespace Phi44.Proofs.W2

local notation "X" => Fin 4 → ℝ

private theorem spectralDifference_integrable {G : X → ℝ} (hG : IntegrableOn G brillouinZone)
    {ν : ℝ} (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) (v : Site →₀ ℝ) :
    IntegrableOn (fun p => ‖latticeFourier v p‖ ^ 2 * (G p - ν⁻¹ * (latticeSymbol p)⁻¹)) brillouinZone := by
  have hm : Continuous (latticeFourier v) := by
    unfold latticeFourier Finsupp.sum momentumDot
    fun_prop
  have hn (p : X) : ‖latticeFourier v p‖ ≤ ∑ y ∈ v.support, |v y| := by
    unfold latticeFourier Finsupp.sum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (hG.sub (hω.const_mul ν⁻¹)).bdd_mul (hm.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn p) 2)

/-- The variance gap is uniform over the centers of bumps with the same
positive mass. The small-coupling bound and its coefficient precede the
choices of the bump and the scale. -/
theorem criticalLatticeBumpVarianceGap (hCov : CriticalCovariance.Stmt) (hFlow : CriticalFlow.Stmt)
    (hStiff : FlowStiffnessEq.Stmt) (hExists : TunedFlowExists.Stmt)
    (hPoint : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalObjectsWellDefined g → IsTranslationInvariant (criticalLaw g) →
      ∀ P : Measure Field,
        IsCenteredGaussianField P (fun x y => (stiffness g)⁻¹ * latticeGreen (x - y)) →
      ∀ {R : ℝ}, 16 ≤ R → ∀ {u : X → ℝ}, Integrable u → HasCompactSupport u →
        (∀ x, 0 ≤ u x) → ∀ (a : X), (∀ x, u x ≠ 0 → euclidNorm (x - a) ≤ 1 / 8) →
        c * (∫ x, u x) ^ 2 / (g⁻¹ + Real.log R) ≤
          (∫ φ, (∫ x, rescaledField R φ x * u x) ^ 2 ∂criticalLaw g) -
            (∫ ψ, (∫ x, rescaledField R ψ x * u x) ^ 2 ∂P) := by
  obtain ⟨g₀, hg₀, c, hc, h⟩ := criticalAnnulusExcess hCov hFlow hStiff hExists hPoint
  obtain ⟨B, hB, hband⟩ := annulusIntegral_lower
  let k := (2 * Real.pi)⁻¹ ^ 4
  refine ⟨g₀, hg₀, k * B * c / 4, by dsimp [k]; positivity, ?_⟩
  intro g hg hg' hw hshift P hP R hR u hu hcu hu₀ a hsup
  obtain ⟨G, hG, hgap⟩ := h g hg hg'
  obtain ⟨v, hv, hmass⟩ := exists_cellWeights_annulus hR hu hcu hu₀ hsup
  have hpos : 0 ≤ ∫ x, u x := integral_nonneg hu₀
  have hband' := hband hg hc.le (show 0 ≤ (1 / 2) * ∫ x, u x by positivity)
    (show 1 ≤ R by linarith only [hR]) v G
    (hgap.mono fun p hp hpz => ⟨(hp hpz).1, (hp hpz).2 R (by linarith only [hR])⟩)
    hmass (spectralDifference_integrable hG.1 hw.integrableOn_inv_latticeSymbol v)
  simp_rw [fun φ => (hv φ).2]
  rw [pairedSecondMomentDifference (hw.isFreeState (criticalMass g)) hshift hG
    hw.integrableOn_inv_latticeSymbol hP v]
  calc
    _ = k * (B * ((1 / 2) * ∫ x, u x) ^ 2 * (c / (g⁻¹ + Real.log R))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hband' (by dsimp [k]; positivity)

end Phi44.Proofs.W2
