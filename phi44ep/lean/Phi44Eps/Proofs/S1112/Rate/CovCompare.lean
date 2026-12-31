module

public import Phi44Eps.Proofs.S1112.Rate.CovPoint
import Phi44Eps.Proofs.S1112.Rate.Uniform
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.BackwardPath.Version
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Covariance comparison under the observation coupling

Paper lines 4077–4098. All conditional means and covariances live on the
same probability space by the kernel representation.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.AverageRates

open ScalingMoments GrowingSource

variable {ε R S a : ℝ} {g : ℝ≥0∞}

theorem compare_cov_on_coupling {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → Space → ℝ} (hηm : ∀ x, Measurable fun ω => η ω x)
    (hη : ∀ᵐ ω ∂P, IsC2Source (η ω)) {k k' : Ω → Field} (hkm : Measurable k) (hk'm : Measurable k')
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hw : CriticalObjectsWellDefined ε g)
    {f q : Space → ℝ} (hf : IsC2Test a f) (hq : IsC2Test a q) (ha : 1 ≤ a)
    {Cobs Camp C W d e K : ℝ} (hCobs : 0 ≤ Cobs) (hCamp : 0 ≤ Camp) (hC : 0 ≤ C)
    (hW : 0 ≤ W) (hd : 0 < d) (he : 0 < e)
    (hamp : ∫⁻ ω, ENNReal.ofReal (c2Amplitude (η ω) 0 ^ (160 : ℝ)) ∂P ≤ ENNReal.ofReal Camp)
    (hdiffR : ∀ z, ∫⁻ ω, ENNReal.ofReal (|sourceDiscrepancy ε R (k ω) (η ω) z| ^ (2 : ℝ)) ∂P ≤ ENNReal.ofReal (Cobs * d ^ (2 : ℝ)))
    (hdiffS : ∀ z, ∫⁻ ω, ENNReal.ofReal (|sourceDiscrepancy ε S (k' ω) (η ω) z| ^ (2 : ℝ)) ∂P ≤ ENNReal.ofReal (Cobs * e ^ (2 : ℝ)))
    (hwRf : ∑' z, influenceWeight ε g R a f z ≤ ENNReal.ofReal W)
    (hwRq : ∑' z, influenceWeight ε g R a q z ≤ ENNReal.ofReal W)
    (hwSf : ∑' z, influenceWeight ε g S a f z ≤ ENNReal.ofReal W)
    (hwSq : ∑' z, influenceWeight ε g S a q z ≤ ENNReal.ofReal W)
    (hRateR : ∀ h : Space → ℝ, IsC2Source h →
      |runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f] - fixedWDeriv ε h ![a⁻¹ • f]| ≤ C * d * (1 + c2Amplitude h 0) ^ 80 ∧
      |runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • q] - fixedWDeriv ε h ![a⁻¹ • q]| ≤ C * d * (1 + c2Amplitude h 0) ^ 80 ∧
      |runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f, a⁻¹ • q] - fixedWDeriv ε h ![a⁻¹ • f, a⁻¹ • q]| ≤ C * d * (1 + c2Amplitude h 0) ^ 80)
    (hRateS : ∀ h : Space → ℝ, IsC2Source h →
      |runningWDeriv ε g (criticalMass ε g) S h ![a⁻¹ • f] - fixedWDeriv ε h ![a⁻¹ • f]| ≤ C * e * (1 + c2Amplitude h 0) ^ 80 ∧
      |runningWDeriv ε g (criticalMass ε g) S h ![a⁻¹ • q] - fixedWDeriv ε h ![a⁻¹ • q]| ≤ C * e * (1 + c2Amplitude h 0) ^ 80 ∧
      |runningWDeriv ε g (criticalMass ε g) S h ![a⁻¹ • f, a⁻¹ • q] - fixedWDeriv ε h ![a⁻¹ • f, a⁻¹ • q]| ≤ C * e * (1 + c2Amplitude h 0) ^ 80)
    (hlawR : ∀ (Ω' : Type) [MeasurableSpace Ω'] (Q : Measure Ω') (φ : Ω' → Field) (H : ℝ → Ω' → Field),
      IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H Q → P.map k = Q.map (H R))
    (hlawS : ∀ (Ω' : Type) [MeasurableSpace Ω'] (Q : Measure Ω') (φ : Ω' → Field) (H : ℝ → Ω' → Field),
      IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H Q → P.map k' = Q.map (H S))
    (h2fR : Integrable (fun φ => rescaledField ε R f φ ^ 2) (criticalLaw ε g))
    (h2qR : Integrable (fun φ => rescaledField ε R q φ ^ 2) (criticalLaw ε g))
    (h2fS : Integrable (fun φ => rescaledField ε S f φ ^ 2) (criticalLaw ε g))
    (h2qS : Integrable (fun φ => rescaledField ε S q φ ^ 2) (criticalLaw ε g))
    (hKR : ∫ φ, rescaledField ε R f φ ^ 2 ∂criticalLaw ε g ≤ K)
    (hKS : ∫ φ, rescaledField ε S q φ ^ 2 ∂criticalLaw ε g ≤ K) :
    |(∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalLaw ε g) -
      ∫ φ, rescaledField ε S f φ * rescaledField ε S q φ ∂criticalLaw ε g| ≤
      let J := max 1 (16 * Real.exp (2 * a * W))
      let A := 4 * (4 * Cobs * W ^ 2 * J ^ 2) + 2 * ((a ^ 2 * C) ^ 2 * ((2 + a) ^ 160 * (1 + Camp)))
      (A + K + (A + 1) / 2) * (d + e) := by
  obtain ⟨κ, hκ, hκeq, hk, hcond⟩ := exists_conditionalKernel hε hgb.1 (one_pos.trans_le hR) hw hkm hlawR
  obtain ⟨κ', hκ', hκeq', hk', hcond'⟩ := exists_conditionalKernel hε hgb.1 (one_pos.trans_le hS) hw hk'm hlawS
  have ha0 := zero_le_one.trans ha
  have hloc (r : ℝ) (hr : 1 ≤ r) (u : Space → ℝ) (hu : IsC2Test a u) : IsLocal (rescaledField ε r u) := by
    simp only [show rescaledField ε r u = linearSum (testBox a r) (unitSource ε r u) from funext (rescaledField_eq (cube_of_test hu) hr)]
    exact isLocal_linearSum _ _
  have hμ : HasExpMoments (criticalLaw ε g) := (ScalingMoments.absQuadratic_le hε hgb le_rfl ∅ 0).1
  let M := fun ω => ∫ φ, rescaledField ε R f φ ∂κ (k ω)
  let N := fun ω => ∫ φ, rescaledField ε R q φ ∂κ (k ω)
  let M' := fun ω => ∫ φ, rescaledField ε S f φ ∂κ' (k' ω)
  let N' := fun ω => ∫ φ, rescaledField ε S q φ ∂κ' (k' ω)
  let H := fun ω => ∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂κ (k ω)
  let H' := fun ω => ∫ φ, rescaledField ε S f φ * rescaledField ε S q φ ∂κ' (k' ω)
  let Z := fun ω => H ω - M ω * N ω
  let Z' := fun ω => H' ω - M' ω * N' ω
  have hM : Measurable M := ((hloc R hR f hf).continuous.measurable.stronglyMeasurable.integral_kernel.measurable).comp hkm
  have hN : Measurable N := ((hloc R hR q hq).continuous.measurable.stronglyMeasurable.integral_kernel.measurable).comp hkm
  have hM' : Measurable M' := ((hloc S hS f hf).continuous.measurable.stronglyMeasurable.integral_kernel.measurable).comp hk'm
  have hN' : Measurable N' := ((hloc S hS q hq).continuous.measurable.stronglyMeasurable.integral_kernel.measurable).comp hk'm
  have hH : Measurable H := (((hloc R hR f hf).mul (hloc R hR q hq)).continuous.measurable.stronglyMeasurable.integral_kernel.measurable).comp hkm
  have hH' : Measurable H' := (((hloc S hS f hf).mul (hloc S hS q hq)).continuous.measurable.stronglyMeasurable.integral_kernel.measurable).comp hk'm
  have hZ : Measurable Z := hH.sub (hM.mul hN)
  have hZ' : Measurable Z' := hH'.sub (hM'.mul hN')
  have hfR := (hcond _ (hloc R hR f hf).continuous.measurable ((hloc R hR f hf).integrable hμ)).2.2 h2fR
  have hqR := (hcond _ (hloc R hR q hq).continuous.measurable ((hloc R hR q hq).integrable hμ)).2.2 h2qR
  have hfS := (hcond' _ (hloc S hS f hf).continuous.measurable ((hloc S hS f hf).integrable hμ)).2.2 h2fS
  have hqS := (hcond' _ (hloc S hS q hq).continuous.measurable ((hloc S hS q hq).integrable hμ)).2.2 h2qS
  obtain ⟨hHI, hHR, -⟩ := hcond _ ((hloc R hR f hf).mul (hloc R hR q hq)).continuous.measurable (((hloc R hR f hf).mul (hloc R hR q hq)).integrable hμ)
  obtain ⟨hHI', hHS, -⟩ := hcond' _ ((hloc S hS f hf).mul (hloc S hS q hq)).continuous.measurable (((hloc S hS f hf).mul (hloc S hS q hq)).integrable hμ)
  have hZI : Integrable Z P := hHI.sub (((memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2 hfR.1).integrable_mul
    ((memLp_two_iff_integrable_sq hN.aestronglyMeasurable).2 hqR.1))
  have hZI' : Integrable Z' P := hHI'.sub (((memLp_two_iff_integrable_sq hM'.aestronglyMeasurable).2 hfS.1).integrable_mul
    ((memLp_two_iff_integrable_sq hN'.aestronglyMeasurable).2 hqS.1))
  obtain ⟨ηv, -, hηeq, hηvm⟩ := BackPath.exists_version hη (fun z => (hηm z).aemeasurable)
  let A : Ω → ℝ := fun ω => c2Amplitude (ηv ω) 0
  have hA := hηvm 0
  have hA0 (ω : Ω) : 0 ≤ A ω := BackPath.c2Amplitude_nonneg _ _
  have hAmp : ∫⁻ ω, ENNReal.ofReal (A ω ^ (160 : ℝ)) ∂P ≤ ENNReal.ofReal Camp := by
    refine le_trans (le_of_eq (lintegral_congr_ae (hηeq.mono fun ω h => ?_))) hamp
    simp only [A, h]
  let J := max 1 (16 * Real.exp (2 * a * W))
  have hJ : 0 ≤ J := zero_le_one.trans (le_max_left _ _)
  let Df := fun ω => observationError ε g R a f (k ω) (η ω)
  let Dq := fun ω => observationError ε g R a q (k ω) (η ω)
  let Ef := fun ω => observationError ε g S a f (k' ω) (η ω)
  let Eq := fun ω => observationError ε g S a q (k' ω) (η ω)
  let D := fun ω => ENNReal.ofReal J * (Df ω + Dq ω)
  let E := fun ω => ENNReal.ofReal J * (Ef ω + Eq ω)
  let G := fun ω => ENNReal.ofReal (a ^ 2 * C * (d + e) * (1 + a + A ω) ^ 80)
  have hDf : Measurable Df := measurable_observationError hkm hηm f
  have hDq : Measurable Dq := measurable_observationError hkm hηm q
  have hEf : Measurable Ef := measurable_observationError hk'm hηm f
  have hEq : Measurable Eq := measurable_observationError hk'm hηm q
  have hDm : Measurable D := (hDf.add hDq).const_mul _
  have hEm : Measurable E := (hEf.add hEq).const_mul _
  have hGm : Measurable G := (((hA.const_add (1 + a)).pow_const 80).const_mul _).ennreal_ofReal
  let U := 4 * Cobs * W ^ 2 * J ^ 2
  let V := (a ^ 2 * C) ^ 2 * ((2 + a) ^ 160 * (1 + Camp))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hsumSq {F Q : Ω → ℝ≥0∞} (hmF : Measurable F) (hmQ : Measurable Q) {b : ℝ}
      (hF : ∫⁻ ω, F ω ^ 2 ∂P ≤ ENNReal.ofReal (Cobs * W ^ 2 * b ^ 2))
      (hQ : ∫⁻ ω, Q ω ^ 2 ∂P ≤ ENNReal.ofReal (Cobs * W ^ 2 * b ^ 2)) :
      ∫⁻ ω, (ENNReal.ofReal J * (F ω + Q ω)) ^ 2 ∂P ≤ ENNReal.ofReal (U * b ^ 2) := by
    simp only [mul_pow]
    have hm : Measurable (fun ω => (F ω + Q ω) ^ 2) := (hmF.add hmQ).pow_const 2
    rw [lintegral_const_mul _ hm]
    refine (mul_le_mul_right (lintegral_add_sq_le hmF hmQ) _).trans ?_
    refine (mul_le_mul_right (mul_le_mul_right (add_le_add hF hQ) _) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow hJ, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [U]
    ring
  have hD := hsumSq hDf hDq (observationError_sq_le hkm hηm hCobs hW hwRf hdiffR) (observationError_sq_le hkm hηm hCobs hW hwRq hdiffR)
  have hE := hsumSq hEf hEq (observationError_sq_le hk'm hηm hCobs hW hwSf hdiffS) (observationError_sq_le hk'm hηm hCobs hW hwSq hdiffS)
  have hG : ∫⁻ ω, G ω ^ 2 ∂P ≤ ENNReal.ofReal (V * (d + e) ^ 2) :=
    scaled_amplitude_sq_bound hA hA0 ha0 hCamp (by positivity : 0 ≤ a ^ 2 * C) (add_nonneg hd.le he.le) hAmp
  have hCommon : ∀ᵐ ω ∂P,
      ENNReal.ofReal |M ω - M' ω| ≤ D ω + E ω + G ω ∧
      ENNReal.ofReal |N ω - N' ω| ≤ D ω + E ω + G ω ∧
      ENNReal.ofReal |Z ω - Z' ω| ≤ D ω + E ω + G ω := by
    filter_upwards [hη, hηeq, hk, hk'] with ω hh heq hkr hks
    have hJ1 : 1 ≤ J := le_max_left _ _
    have hDfD := left_le_scaled_sum hJ1 (Df ω) (Dq ω)
    have hDqD := right_le_scaled_sum hJ1 (Df ω) (Dq ω)
    have hEfE := left_le_scaled_sum hJ1 (Ef ω) (Eq ω)
    have hEqE := right_le_scaled_sum hJ1 (Ef ω) (Eq ω)
    have hmf := point_mean_error hε hgb hR hS hw hf ha hh hkr hks hC hd.le he.le (hRateR _ hh).1 (hRateS _ hh).1
    have hmq := point_mean_error hε hgb hR hS hw hq ha hh hkr hks hC hd.le he.le (hRateR _ hh).2.1 (hRateS _ hh).2.1
    have hc := point_cov_error hε hgb hR hS hw hf hq ha hh hkr hks hC hW hd.le he.le hwRf hwRq hwSf hwSq (hRateR _ hh).2.2 (hRateS _ hh).2.2
    have hmf' := hmf.trans (add_le_add (add_le_add hDfD hEfE) le_rfl)
    have hmq' := hmq.trans (add_le_add (add_le_add hDqD hEqE) le_rfl)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [M, M', hκeq _ hkr, hκeq' _ hks, D, E, G, A, heq] using hmf'
    · simpa only [N, N', hκeq _ hkr, hκeq' _ hks, D, E, G, A, heq] using hmq'
    · simpa only [Z, Z', H, H', M, M', N, N', hκeq _ hkr, hκeq' _ hks, ← conditionalCov_eq,
        D, E, Df, Dq, Ef, Eq, G, A, J, heq] using hc
  obtain ⟨hDM, hBM⟩ := combined_sq_bound (hM.sub hM') hDm hEm hGm hU hV hd.le he.le hD hE hG (hCommon.mono fun _ h => h.1)
  obtain ⟨hDN, hBN⟩ := combined_sq_bound (hN.sub hN') hDm hEm hGm hU hV hd.le he.le hD hE hG (hCommon.mono fun _ h => h.2.1)
  obtain ⟨hDZ, hBZ⟩ := combined_sq_bound (hZ.sub hZ') hDm hEm hGm hU hV hd.le he.le hD hE hG (hCommon.mono fun _ h => h.2.2)
  have hfinal := conditional_product_pair_le hM hN hM' hN' hZ hZ' (add_pos hd he)
    hfR.1 hqR.1 hfS.1 hqS.1 (hfR.2.trans hKR) (hqS.2.trans hKS) hZI hZI'
    hDM hDN hDZ hBM hBN hBZ
  have hZeq (ω : Ω) : M ω * N ω + Z ω = H ω := by simp only [Z]; ring
  have hZeq' (ω : Ω) : M' ω * N' ω + Z' ω = H' ω := by simp only [Z']; ring
  simp only [hZeq, hZeq'] at hfinal
  change (∫ ω, H ω ∂P) = _ at hHR
  change (∫ ω, H' ω ∂P) = _ at hHS
  rwa [hHR, hHS] at hfinal

end Phi44Eps.Proofs.AverageRates
