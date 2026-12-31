module

public import Phi44.Proofs.S9.Crit.MomentumGrid
public import Phi44.Proofs.S9.Crit.SpectralMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Compactness and test integrals of the finite-volume spectral measures,
paper lines 2890–2896. -/

open Filter MeasureTheory Set Finset
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

/-- Atomic measure with weights normalized by the number of grid sites. -/
@[expose] public noncomputable def criticalAtomicSpectrum (N : ℕ) [NeZero N] (w : TorusSite N → ℝ) :
    FiniteMeasure (Fin 4 → ℝ) := by
  classical
  let μ (j : TorusSite N) := ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w j) •
    Measure.dirac (criticalCenteredMomentum j)
  let hμ (j : TorusSite N) : IsFiniteMeasure (μ j) := ⟨by
    simp only [μ, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : ∀ j, IsFiniteMeasure (μ j) := hμ
  exact ⟨Measure.sum μ, inferInstance⟩

/-- Integration of a bounded continuous test against the atomic measure. -/
public theorem critical_atomic_integral {N : ℕ} [NeZero N] (w : TorusSite N → ℝ) (hw : ∀ j, 0 ≤ w j)
    (F : BoundedContinuousFunction (Fin 4 → ℝ) ℝ) :
    (∫ p, F p ∂(criticalAtomicSpectrum N w : Measure (Fin 4 → ℝ))) =
      (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N, w j * F (criticalCenteredMomentum j) := by
  classical
  change (∫ p, F p ∂Measure.sum (fun j : TorusSite N => ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w j) •
    Measure.dirac (criticalCenteredMomentum j))) = _
  have hI (j : TorusSite N) : Integrable F (ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w j) •
      Measure.dirac (criticalCenteredMomentum j)) :=
    (F.integrable _).smul_measure ENNReal.ofReal_ne_top
  rw [Measure.sum_fintype, integral_finsetSum_measure (fun j _ => hI j), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hw j)), smul_eq_mul]
  ring

/-- The nonnegative test integral is the corresponding weighted finite sum. -/
public theorem critical_atomic_lintegral {N : ℕ} [NeZero N] (w : TorusSite N → ℝ)
    (F : (Fin 4 → ℝ) → ℝ≥0∞) :
    (∫⁻ p, F p ∂(criticalAtomicSpectrum N w : Measure (Fin 4 → ℝ))) =
      ∑ j : TorusSite N, ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w j) * F (criticalCenteredMomentum j) := by
  change (∫⁻ p, F p ∂Measure.sum (fun j : TorusSite N => ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w j) •
    Measure.dirac (criticalCenteredMomentum j))) = _
  rw [Measure.sum_fintype, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Lebesgue measure on the Brillouin cube with the paper's Fourier normalization. -/
@[expose] public noncomputable def criticalBrillouinMeasure : FiniteMeasure (Fin 4 → ℝ) :=
  ⟨ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) • volume.restrict brillouinZone, by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (show IsCompact brillouinZone from isCompact_Icc).measure_lt_top⟩

/-- The equal-weight grids converge weakly to the normalized Brillouin measure. -/
public theorem critical_atomic_uniform_limit (hR : RiemannSum.ofCellOscillation.Stmt)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) (hEven : ∀ n, Even (L n)) :
    Tendsto (fun n => criticalAtomicSpectrum (L n) 1) atTop (𝓝 criticalBrillouinMeasure) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have h (n : ℕ) :
      ∫ p, F p ∂(criticalAtomicSpectrum (L n) 1 : Measure (Fin 4 → ℝ)) =
        (L n : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (L n), F (criticalCenteredMomentum j) := by
    simpa only [Pi.one_apply, one_mul] using critical_atomic_integral (N := L n) 1 (fun _ => zero_le_one) F
  simp only [h]
  change Tendsto _ _ (𝓝 (∫ p, F p ∂ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) • volume.restrict brillouinZone))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  exact critical_centeredGrid_limit hR F.continuous.continuousOn hL hEven

/-- Spectral measures of bounded total mass have a weak cluster point. -/
public theorem critical_atomic_cluster {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    {w : ∀ n, TorusSite (L n) → ℝ} (hw : ∀ n j, 0 ≤ w n j)
    {C : ℝ≥0} (hmass : ∀ᶠ n in atTop, (L n : ℝ)⁻¹ ^ 4 * ∑ j, w n j ≤ (C : ℝ)) :
    ∃ μ : FiniteMeasure (Fin 4 → ℝ),
      (μ : Measure (Fin 4 → ℝ)) brillouinZoneᶜ = 0 ∧
        MapClusterPt μ atTop (fun n => criticalAtomicSpectrum (L n) (w n)) := by
  have hc := isCompact_setOfPred_finiteMeasure_le_of_isCompact C (show IsCompact brillouinZone from isCompact_Icc)
  have hs : ∀ᶠ n in atTop,
      (criticalAtomicSpectrum (L n) (w n)).mass ≤ C ∧
        (criticalAtomicSpectrum (L n) (w n)) (brillouinZoneᶜ) = 0 := by
    filter_upwards [hmass] with n hn
    constructor
    · have h := critical_atomic_integral (w n) (hw n) (1 : BoundedContinuousFunction (Fin 4 → ℝ) ℝ)
      simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one, integral_const, smul_eq_mul] at h
      exact_mod_cast h.trans_le hn
    · have hzero : (criticalAtomicSpectrum (L n) (w n) : Measure (Fin 4 → ℝ)) (brillouinZoneᶜ) = 0 := by
        change Measure.sum (fun j : TorusSite (L n) => ENNReal.ofReal ((L n : ℝ)⁻¹ ^ 4 * w n j) •
          Measure.dirac (criticalCenteredMomentum j)) (brillouinZoneᶜ) = 0
        have hmeas : MeasurableSet brillouinZoneᶜ := (show MeasurableSet brillouinZone from measurableSet_Icc).compl
        rw [Measure.sum_apply _ hmeas]
        refine (tsum_congr (g := fun _ => 0) fun j => ?_).trans tsum_zero
        rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
          indicator_of_notMem (notMem_compl_iff.mpr (criticalCenteredMomentum_mem j)), mul_zero]
      change ((criticalAtomicSpectrum (L n) (w n) : Measure (Fin 4 → ℝ)) (brillouinZoneᶜ)).toNNReal = 0
      rw [hzero, ENNReal.toNNReal_zero]

  have hmem : map (fun n => criticalAtomicSpectrum (L n) (w n)) atTop ≤ 𝓟
      {μ : FiniteMeasure (Fin 4 → ℝ) | μ.mass ≤ C ∧ μ brillouinZoneᶜ = 0} :=
    le_principal_iff.mpr (mem_map.mpr hs)
  obtain ⟨ν, hνs, hν⟩ := hc.exists_mapClusterPt hmem
  have hz : ((ν : Measure (Fin 4 → ℝ)) brillouinZoneᶜ).toNNReal = 0 := hνs.2
  have hh := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hz
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _), ENNReal.coe_zero] at hh
  exact ⟨ν, hh, hν⟩

end Phi44.Proofs
