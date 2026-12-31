module

public import Phi44.Proofs.P1.OU.SpectralVariance
public import Phi44.Statements.Foundations.P1b.Dynamics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Stationary marginal moments for the lattice process

Stationarity gives the critical law at every nonnegative time. A
singleton in the Green quadratic-form bound controls its spin moments.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44.Proofs

/-- Under stationarity each nonnegative one-time law equals the
initial law. -/
public theorem ou_stationary_critical_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Field} {φ : ℝ → Ω → Field} (hstat : IsStationaryProcess φ P)
    (h0 : HasLaw (φ 0) μ P) {t : ℝ} (ht : 0 ≤ t) : HasLaw (φ t) μ P := by
  refine ⟨hstat.1 t ht, ?_⟩
  have he := hstat.2 t ht 1 (fun _ => 0) (fun _ => le_rfl)
  simp only [zero_add] at he
  have hm (r : ℝ) (hr : 0 ≤ r) :
      AEMeasurable (fun w (_ : Fin 1) => φ r w) P :=
    AEMeasurable.of_eval fun _ => hstat.1 r hr
  have hm' := congrArg (Measure.map (fun f : Fin 1 → Field => f 0)) he
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable (hm t ht),
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable (hm 0 le_rfl)] at hm'
  exact hm'.trans h0.map_eq

/-- The diagonal Green bound gives the same second-moment bound at
all sites of the critical lattice field. -/
public theorem ou_critical_spin_second_moment (hCrit : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Ioo 0 g₀, ∀ x : Site,
      ∫⁻ φ, ‖φ x‖ₑ ^ 2 ∂criticalLaw g ≤ ENNReal.ofReal (latticeGreen 0) := by
  obtain ⟨g₀, hg₀, hVar⟩ := ou_critical_variance_le_green hCrit
  refine ⟨g₀, hg₀, fun g hg x => ?_⟩
  have h := hVar g hg {x} (fun _ => 1)
  simp only [Finset.sum_singleton, one_mul, sub_self] at h
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h.2

/-- A bound for the extended second moment gives an integrable
coordinate and a first-moment bound on a probability space. -/
public theorem ou_first_moment_of_second {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    {C : ℝ≥0∞} (hC : C < ⊤) (hb : ∫⁻ w, ‖f w‖ₑ ^ 2 ∂P ≤ C) :
    Integrable f P ∧ (∫ w, |f w| ∂P) ≤ (C ^ ((2 : ℝ)⁻¹)).toReal := by
  have he : eLpNorm f 2 P ≤ C ^ ((2 : ℝ)⁻¹) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
      ENNReal.toReal_ofNat, one_div]
    simp_rw [ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow hb (by positivity)
  have ht := ENNReal.rpow_lt_top_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹) hC.ne
  have h₁ := (eLpNorm_le_eLpNorm_of_exponent_le (f := f) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans he
  have hMem : MemLp f 1 P := memLp_iff.mpr (h₁.trans_lt ht)
  refine ⟨memLp_one_iff_integrable.mp hMem, ?_⟩
  have hh := ENNReal.toReal_mono ht.ne h₁
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hf] at hh
  simpa only [Real.norm_eq_abs] using hh

end Phi44.Proofs
