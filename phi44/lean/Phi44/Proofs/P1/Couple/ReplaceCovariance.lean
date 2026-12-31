module

public import Phi44.Proofs.P1.Couple.BrillouinMultiplier
import Phi44.Proofs.P1.Couple.InsertField

/-! The covariance replacement and squared-cost combination at paper
lines 3356–3360. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

/-- Starting with the stationary, covariance-matched limit coupling, the
critical spectral estimates yield the joint coupling with both Gaussian
fields and one bound valid for all lattice tests. -/
public theorem coupling_replace_critical_covariance
    (P : Measure (Field × Field × Field)) [IsProbabilityMeasure P] (hP : IsShiftInvariant P)
    {g ν c A B : ℝ} (hg : 0 < g) (hν : 0 < ν) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {G : (Fin 4 → ℝ) → ℝ} (hG : IsCriticalSpectralDensity g G)
    (hInv : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone)
    (hG₀ : ∀ᵐ p ∂volume.restrict brillouinZone, 0 < latticeSymbol p ∧ c / latticeSymbol p ≤ G p)
    (hgap : ∀ᵐ p ∂volume.restrict brillouinZone,
      (√(G p) - √((ν * latticeSymbol p)⁻¹)) ^ 2 ≤
        A / latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹)
    (hφ : P.map Prod.fst = criticalLaw g)
    (hGauss : IsCenteredGaussianField (P.map fun t => t.2.2) (fun x y => twoPoint g (x - y)))
    (hCov : ∀ x y, criticalCovariance g x y = twoPoint g (x - y))
    (hbound : ∀ v : Site →₀ ℝ, (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂P) ≤
      ENNReal.ofReal B * ∫⁻ p in brillouinZone, ENNReal.ofReal (coupling_testWeight g v p)) :
    ∃ Q : Measure (Field × Field × Field), IsProbabilityMeasure Q ∧ IsShiftInvariant Q ∧
      Q.map Prod.fst = criticalLaw g ∧
      IsCenteredGaussianField (Q.map fun t => t.2.1) (fun x y => ν⁻¹ * latticeGreen (x - y)) ∧
      IsCenteredGaussianField (Q.map fun t => t.2.2) (criticalCovariance g) ∧
      ∀ v : Site →₀ ℝ,
        let R := ENNReal.ofReal (2 * (B + A * (2 * Real.pi)⁻¹ ^ 4)) *
          ∫⁻ p in brillouinZone, ENNReal.ofReal (coupling_testWeight g v p)
        (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.1) ^ 2) ∂Q) ≤ R ∧
        (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂Q) ≤ R := by
  obtain ⟨Y, hY, hYe, hOut, hcost⟩ :=
    coupling_change_brillouin_density P hP hg hν hc hG hInv hG₀ hgap hGauss
  let W (v : Site →₀ ℝ) := ∫⁻ p in brillouinZone, ENNReal.ofReal (coupling_testWeight g v p)
  let a := A * (2 * Real.pi)⁻¹ ^ 4
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hchange (v : Site →₀ ℝ) :
      (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.2.2 - Y t) ^ 2) ∂P) ≤ ENNReal.ofReal a * W v := by
    have hh := (hcost v).2
    rw [← mul_assoc] at hh
    have hpos : ∀ p : Fin 4 → ℝ, 0 ≤ coupling_testWeight g v p := by
      intro p
      have hω : 0 ≤ latticeSymbol p :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _))
      unfold coupling_testWeight
      positivity
    dsimp only [W]
    rw [← ofReal_integral_eq_lintegral_ofReal (hcost v).1
      (Filter.Eventually.of_forall fun _ => sq_nonneg _), ← ofReal_integral_eq_lintegral_ofReal
      (coupling_testWeight_integrable_of_inverse hg v hInv) (Filter.Eventually.of_forall hpos),
      ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal hh
  obtain ⟨Q, hQ, hQs, hQφ, hy, hx, hb⟩ := coupling_insert_field P hP Y hY hYe
    (fun v => ENNReal.ofReal B * W v) (fun v => ENNReal.ofReal a * W v) hbound hchange
  refine ⟨Q, hQ, hQs, hQφ.trans hφ, ?_, ?_, fun v => ?_⟩
  · rw [hy]
    exact hOut
  · rw [hx, funext fun x => funext (hCov x)]
    exact hGauss
  · have hEq : 2 * (ENNReal.ofReal B * W v + ENNReal.ofReal a * W v) =
        ENNReal.ofReal (2 * (B + a)) * W v := by
      rw [← add_mul, ← ENNReal.ofReal_add hB ha, ← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
    have hle : B ≤ 2 * (B + a) := by linarith only [hB, ha]
    exact ⟨(hb v).1.trans_eq hEq, (hb v).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)⟩

end Phi44.Proofs
