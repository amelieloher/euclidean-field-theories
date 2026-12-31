module

public import Phi44Eps.Proofs.S1112.Rate.PointError
public import Phi44Eps.Proofs.S1112.Rate.AmpScale
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S9.BackwardPath.Version
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions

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
theorem coupled_log_sq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → Space → ℝ} (hηm : ∀ x, Measurable fun ω => η ω x)
    (hη : ∀ᵐ ω ∂P, IsC2Source (η ω)) {k k' : Ω → Field} (hkm : Measurable k) (hk'm : Measurable k')
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hw : CriticalObjectsWellDefined ε g)
    {f : Space → ℝ} (hf : IsC2Test a f) (ha : 1 ≤ a)
    {Cobs Camp C W d e : ℝ} (hCobs : 0 ≤ Cobs) (hCamp : 0 ≤ Camp) (hC : 0 ≤ C)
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
    (hk : ∀ᵐ ω ∂P, IsSource (k ω)) (hk' : ∀ᵐ ω ∂P, IsSource (k' ω))
    {F : Ω → ℝ} (hFm : Measurable F)
    (hF : ∀ᵐ ω ∂P, F ω = conditionalLog ε g R f (k ω) - conditionalLog ε g S f (k' ω)) :
    Integrable (fun ω => F ω ^ 2) P ∧ ∫ ω, F ω ^ 2 ∂P ≤
      (4 * (Cobs * W ^ 2) + 2 * ((a * C) ^ 2 * ((2 + a) ^ 160 * (1 + Camp)))) * (d + e) ^ 2 := by
  obtain ⟨ηv, hηv, hηeq, hηvm⟩ := BackPath.exists_version hη (fun z => (hηm z).aemeasurable)
  let A : Ω → ℝ := fun ω => c2Amplitude (ηv ω) 0
  have hA : Measurable A := hηvm 0
  have hA0 (ω : Ω) : 0 ≤ A ω := BackPath.c2Amplitude_nonneg _ _
  have hAmp : ∫⁻ ω, ENNReal.ofReal (A ω ^ (160 : ℝ)) ∂P ≤ ENNReal.ofReal Camp := by
    refine le_trans (le_of_eq (lintegral_congr_ae (hηeq.mono fun ω h => ?_))) hamp
    simp only [A, h]
  let D : Ω → ℝ≥0∞ := fun ω => observationError ε g R a f (k ω) (η ω)
  let E : Ω → ℝ≥0∞ := fun ω => observationError ε g S a f (k' ω) (η ω)
  let G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (a * C * (d + e) * (1 + a + A ω) ^ 80)
  have hDm : Measurable D := measurable_observationError hkm hηm f
  have hEm : Measurable E := measurable_observationError hk'm hηm f
  have hGm : Measurable G := (((hA.const_add (1 + a)).pow_const 80).const_mul _).ennreal_ofReal
  have hD := observationError_sq_le hkm hηm hCobs hW hwR hdiffR
  have hE := observationError_sq_le hk'm hηm hCobs hW hwS hdiffS
  have hG : ∫⁻ ω, G ω ^ 2 ∂P ≤ ENNReal.ofReal (((a * C) ^ 2 * ((2 + a) ^ 160 * (1 + Camp))) * (d + e) ^ 2) :=
    scaled_amplitude_sq_bound hA hA0 (zero_le_one.trans ha) hCamp (by positivity : 0 ≤ a * C) (add_nonneg hd.le he.le) hAmp
  have hpoint : ∀ᵐ ω ∂P, ENNReal.ofReal |F ω| ≤ D ω + E ω + G ω := by
    filter_upwards [hη, hηeq, hk, hk', hF] with ω hh heq hkr hks hFω
    rw [hFω]
    have h := point_log_error hε hgb hR hS hw hf ha hh hkr hks hC hd.le he.le hRateR hRateS
    simpa only [D, E, G, A, heq] using h
  exact combined_sq_bound hFm hDm hEm hGm
    (by positivity : 0 ≤ Cobs * W ^ 2)
    (by positivity : 0 ≤ (a * C) ^ 2 * ((2 + a) ^ 160 * (1 + Camp))) hd.le he.le hD hE hG hpoint

end Phi44Eps.Proofs.AverageRates
