module

public import Phi44Eps.Proofs.S1112.Rate.LogError
public import Phi44Eps.Proofs.S1112.Rate.Finish
public import Phi44Eps.Proofs.S1112.Rate.Law
import Phi44Eps.Proofs.S1112.Rate.Uniform
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S9.BackwardPath.Version
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The estimate between two finite lengths

Paper lines 4060–4072. The common smooth source is used at both lengths,
so the fixed-point mean cancels from the difference.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.AverageRates

open ScalingMoments GrowingSource

variable {ε R S a : ℝ} {g : ℝ≥0∞}

/-- The random conditional logarithms are square integrable in difference.
The rate for the deterministic conditional means is supplied by the
fixed-point comparison at the two lengths. -/
theorem compare_laplace_on_coupling {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → Space → ℝ} (hηm : ∀ x, Measurable fun ω => η ω x)
    (hη : ∀ᵐ ω ∂P, IsC2Source (η ω)) {k k' : Ω → Field} (hkm : Measurable k) (hk'm : Measurable k')
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hw : CriticalObjectsWellDefined ε g)
    {f : Space → ℝ} (hf : IsC2Test a f) (ha : 1 ≤ a)
    {Cobs Camp C W d e K : ℝ} (hCobs : 0 ≤ Cobs) (hCamp : 0 ≤ Camp) (hC : 0 ≤ C)
    (hW : 0 ≤ W) (hd : 0 < d) (he : 0 < e)
    (hamp : ∫⁻ ω, ENNReal.ofReal (c2Amplitude (η ω) 0 ^ (160 : ℝ)) ∂P ≤ ENNReal.ofReal Camp)
    (hdiffR : ∀ z, ∫⁻ ω, ENNReal.ofReal (|sourceDiscrepancy ε R (k ω) (η ω) z| ^ (2 : ℝ)) ∂P ≤ ENNReal.ofReal (Cobs * d ^ (2 : ℝ)))
    (hdiffS : ∀ z, ∫⁻ ω, ENNReal.ofReal (|sourceDiscrepancy ε S (k' ω) (η ω) z| ^ (2 : ℝ)) ∂P ≤ ENNReal.ofReal (Cobs * e ^ (2 : ℝ)))
    (hwR : ∑' z, influenceWeight ε g R a f z ≤ ENNReal.ofReal W)
    (hwS : ∑' z, influenceWeight ε g S a f z ≤ ENNReal.ofReal W)
    (hRateR : ∀ h : Space → ℝ, IsC2Source h →
      |runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f] - fixedWDeriv ε h ![a⁻¹ • f]| ≤ C * d * (1 + c2Amplitude h 0) ^ 80)
    (hRateS : ∀ h : Space → ℝ, IsC2Source h →
      |runningWDeriv ε g (criticalMass ε g) S h ![a⁻¹ • f] - fixedWDeriv ε h ![a⁻¹ • f]| ≤ C * e * (1 + c2Amplitude h 0) ^ 80)
    (hlawR : ∀ (Ω' : Type) [MeasurableSpace Ω'] (Q : Measure Ω') (φ : Ω' → Field) (H : ℝ → Ω' → Field),
      IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H Q → P.map k = Q.map (H R))
    (hlawS : ∀ (Ω' : Type) [MeasurableSpace Ω'] (Q : Measure Ω') (φ : Ω' → Field) (H : ℝ → Ω' → Field),
      IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H Q → P.map k' = Q.map (H S))
    (hexpR : Integrable (fun φ => Real.exp (rescaledField ε R f φ)) (criticalLaw ε g))
    (hexpS : Integrable (fun φ => Real.exp (rescaledField ε S f φ)) (criticalLaw ε g))
    (hexp2R : Integrable (fun φ => Real.exp (rescaledField ε R f φ) ^ 2) (criticalLaw ε g))
    (hexp2S : Integrable (fun φ => Real.exp (rescaledField ε S f φ) ^ 2) (criticalLaw ε g))
    (hKR : ∫ φ, Real.exp (rescaledField ε R f φ) ^ 2 ∂criticalLaw ε g ≤ K)
    (hKS : ∫ φ, Real.exp (rescaledField ε S f φ) ^ 2 ∂criticalLaw ε g ≤ K) :
    |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g) -
      Real.log (∫ φ, Real.exp (rescaledField ε S f φ) ∂criticalLaw ε g)| ≤
      (4 * (Cobs * W ^ 2) + 2 * ((a * C) ^ 2 * ((2 + a) ^ 160 * (1 + Camp))) + 4 * K) / 2 * (d + e) := by
  obtain ⟨κ, hκ, hκeq, hk, hcond⟩ := exists_conditionalKernel hε hgb.1 (one_pos.trans_le hR) hw hkm hlawR
  obtain ⟨κ', hκ', hκeq', hk', hcond'⟩ := exists_conditionalKernel hε hgb.1 (one_pos.trans_le hS) hw hk'm hlawS
  have hFm (r : ℝ) (hr : 1 ≤ r) : Measurable (fun φ => Real.exp (rescaledField ε r f φ)) := by
    simp only [rescaledField_eq (cube_of_test hf) hr]
    exact (isLocal_exp_linearSum _ _).continuous.measurable
  let L : Ω → ℝ := fun ω => ∫ φ, Real.exp (rescaledField ε R f φ) ∂κ (k ω)
  let L' : Ω → ℝ := fun ω => ∫ φ, Real.exp (rescaledField ε S f φ) ∂κ' (k' ω)
  have hm : Measurable L := ((hFm R hR).stronglyMeasurable.integral_kernel.measurable).comp hkm
  have hm' : Measurable L' := ((hFm S hS).stronglyMeasurable.integral_kernel.measurable).comp hk'm
  obtain ⟨hi, hI, hsq⟩ := hcond _ (hFm R hR) hexpR
  obtain ⟨hi', hI', hsq'⟩ := hcond' _ (hFm S hS) hexpS
  obtain ⟨hi2, hI2⟩ := hsq hexp2R
  obtain ⟨hi2', hI2'⟩ := hsq' hexp2S
  have hF : ∀ᵐ ω ∂P, Real.log (L ω) - Real.log (L' ω) =
      conditionalLog ε g R f (k ω) - conditionalLog ε g S f (k' ω) := by
    filter_upwards [hk, hk'] with ω hkr hks
    simp only [L, L', hκeq _ hkr, hκeq' _ hks, conditionalLog]
  obtain ⟨hdI, hdB⟩ := coupled_log_sq hηm hη hkm hk'm hε hgb hR hS hw hf ha hCobs hCamp hC hW hd he
    hamp hdiffR hdiffS hwR hwS hRateR hRateS hk hk' (hm.log.sub hm'.log) hF
  have hpos : ∀ᵐ ω ∂P, 0 < L ω := by
    filter_upwards [hk] with ω hwk
    have he := (LogZ.cutLaw_exists hε hgb (one_pos.trans_le hR) (hw.cutSusceptibility_lt_top R (one_pos.trans_le hR)) hwk).2
    have hP := he.1
    simp only [L, hκeq _ hwk, rescaledField_eq (cube_of_test hf) hR]
    exact integral_exp_pos ((isLocal_exp_linearSum _ _).integrable he)
  have hpos' : ∀ᵐ ω ∂P, 0 < L' ω := by
    filter_upwards [hk'] with ω hwk
    have he := (LogZ.cutLaw_exists hε hgb (one_pos.trans_le hS) (hw.cutSusceptibility_lt_top S (one_pos.trans_le hS)) hwk).2
    have hP := he.1
    simp only [L', hκeq' _ hwk, rescaledField_eq (cube_of_test hf) hS]
    exact integral_exp_pos ((isLocal_exp_linearSum _ _).integrable he)
  have hlower : 1 ≤ ∫ ω, L ω ∂P := hI ▸ critical_exp_ge_one hε hgb hR (cube_of_test hf)
  have hlower' : 1 ≤ ∫ ω, L' ω ∂P := hI' ▸ critical_exp_ge_one hε hgb hS (cube_of_test hf)
  have hfinal := laplace_pair_le hm hm' hi hi' hpos hpos' hlower hlower' (add_pos hd he)
    hi2 hi2' (hI2.trans hKR) (hI2'.trans hKS) hdI hdB
  rwa [hI, hI'] at hfinal

end Phi44Eps.Proofs.AverageRates
