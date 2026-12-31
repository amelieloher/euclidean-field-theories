module

public import Comparator.Dynamics.SolutionBasic
import Phi44.Defs.P1b.Critical
import Phi44.Defs.S1011.Domains
import Phi44.Proofs.Closed.ProofsApproxGaussianIBP
import Phi44.Proofs.Closed.ProofsEquilibriumDynamics
import Phi44.Proofs.Closed.ProofsFiniteLengthStiffnessMobility
import Phi44.Statements.Foundations.P1b.Dynamics
import Phi44.Statements.P1.SusceptibilityAsymptotics
import Phi44.Statements.P1b.EquilibriumDynamics
import Phi44.Statements.P1b.FiniteLength
import Phi44.Statements.P1b.GaussianIBP

/-!
# Proof of the Dynamics challenge

The translations identify the critical laws, the conditions on solutions, and the quantities appearing in the three
statements. The closed library proofs then supply the three parts of the conjunction.
-/

namespace Phi44Comparator.Dynamics

open MeasureTheory

private theorem critical_law_well_defined_iff (g : ℝ) :
    CriticalLawWellDefined g ↔ Phi44.CriticalLawWellDefined g := by
  constructor <;> rintro ⟨hProb, hLimit, hFree, hNonneg, hChi⟩
  · exact ⟨hProb, hLimit, hFree, hNonneg, hChi⟩
  · exact ⟨hProb, hLimit, hFree, hNonneg, hChi⟩

private theorem is_white_noise_iff {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (ν : Measure T) (ξ : (T → ℝ) → Ω → ℝ) (P : Measure Ω) :
    IsWhiteNoise ν ξ P ↔ Phi44.IsWhiteNoise ν ξ P := by
  constructor <;> rintro ⟨hLaw, hLinear⟩
  · exact ⟨hLaw, hLinear⟩
  · exact ⟨hLaw, hLinear⟩

private theorem is_langevin_solution_iff {Ω : Type*} [MeasurableSpace Ω]
    (m g : ℝ) (μ : Measure Field) (ξ : (ℝ × Site → ℝ) → Ω → ℝ)
    (φ : ℝ → Ω → Field) (P : Measure Ω) :
    IsLangevinSolution m g μ ξ φ P ↔ Phi44.IsLangevinSolution m g μ ξ φ P := by
  constructor <;> rintro ⟨hNoise, hLaw, hIndep, hCont, hGrowth, hEq⟩
  · exact ⟨(is_white_noise_iff _ _ _).mp hNoise, hLaw, hIndep, hCont, hGrowth, hEq⟩
  · exact ⟨(is_white_noise_iff _ _ _).mpr hNoise, hLaw, hIndep, hCont, hGrowth, hEq⟩

private theorem is_critical_langevin_iff {Ω : Type*} [MeasurableSpace Ω]
    (g : ℝ) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field) (P : Measure Ω) :
    IsCriticalLangevin g ξ φ P ↔ Phi44.IsCriticalLangevin g ξ φ P :=
  is_langevin_solution_iff (criticalMass g) g (criticalLaw g) ξ φ P

private theorem is_linear_solution_iff {Ω : Type*} [MeasurableSpace Ω]
    (η ν : ℝ) (ξ : (ℝ × Space → ℝ) → Ω → ℝ) (Φ : ℝ → Ω → RealDistribution) (P : Measure Ω) :
    IsLinearSolution η ν ξ Φ P ↔ Phi44.IsLinearSolution η ν ξ Φ P := by
  constructor <;> rintro ⟨hη, hν, hNoise, hGaussian, hMean, hCov, hIndep, hCont, hEq⟩
  · exact ⟨hη, hν, (is_white_noise_iff _ _ _).mp hNoise, hGaussian, hMean, hCov, hIndep, hCont, hEq⟩
  · exact ⟨hη, hν, (is_white_noise_iff _ _ _).mpr hNoise, hGaussian, hMean, hCov, hIndep, hCont, hEq⟩

private theorem critical_objects_well_defined_iff (g : ℝ) :
    CriticalObjectsWellDefined g ↔ Phi44.CriticalObjectsWellDefined g := by
  constructor <;> rintro ⟨hProb, hFree, hChi, hPos, hLimit, hInv⟩
  · exact ⟨hProb, hFree, hChi, hPos, hLimit, hInv⟩
  · exact ⟨hProb, hFree, hChi, hPos, hLimit, hInv⟩

private theorem symbol_well_defined_iff {Ω : Type*} [MeasurableSpace Ω]
    (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) :
    SymbolWellDefined φ P R ↔ Phi44.SymbolWellDefined φ P R := by
  constructor <;> rintro ⟨hInt, hDiff, hSum, hLaplace, hInv, hLimit⟩
  · exact ⟨hInt, hDiff, hSum, hLaplace, hInv, hLimit⟩
  · exact ⟨hInt, hDiff, hSum, hLaplace, hInv, hLimit⟩

private theorem stiffness_defined_eq : @StiffnessDefined = @Phi44.StiffnessDefined := rfl

private theorem critical_mobility_eq : @criticalMobility = @Phi44.criticalMobility := rfl

private theorem stiffness_eq : @stiffness = @Phi44.stiffness := rfl

private theorem free_field_covariance_integrable_eq : @FreeFieldCovarianceIntegrable.Stmt = @Phi44.FreeFieldCovarianceIntegrable.Stmt := rfl

private theorem floor_site_eq : @floorSite = @Phi44.floorSite := rfl

private theorem rescaled_tested_eq : @rescaledTested = @Phi44.rescaledTested := rfl

private theorem rescaled_path_eq : @rescaledPath = @Phi44.rescaledPath := rfl

private theorem tested_path_eq : @testedPath = @Phi44.testedPath := rfl

private theorem critical_law_eq : @criticalLaw = @Phi44.criticalLaw := rfl

private theorem gradient_closable_eq : @GradientClosable = @Phi44.GradientClosable := rfl

private theorem grad_graph_eq : @gradGraph = @Phi44.gradGraph := rfl

private theorem linear_part_eq : @linearPart = @Phi44.linearPart := rfl

private theorem grad_domain_eq : @gradDomain = @Phi44.gradDomain := rfl

private theorem in_slow_spectral_range_eq : @InSlowSpectralRange = @Phi44.InSlowSpectralRange := rfl

private theorem mean_grad_eq : @meanGrad = @Phi44.meanGrad := rfl

private theorem centred_field_eq : @centredField = @Phi44.centredField := rfl

private theorem dyn_stiffness_at_eq : @dynStiffnessAt = @Phi44.dynStiffnessAt := rfl

private theorem dyn_mobility_at_eq : @dynMobilityAt = @Phi44.dynMobilityAt := rfl

private theorem theorem_d_iff : TheoremD ↔ Phi44.EquilibriumDynamics.Stmt := by
  simp only [TheoremD, Phi44.EquilibriumDynamics.Stmt, critical_law_well_defined_iff,
    is_critical_langevin_iff, is_linear_solution_iff,
    stiffness_defined_eq, critical_mobility_eq, stiffness_eq,
    free_field_covariance_integrable_eq, floor_site_eq, rescaled_tested_eq,
    rescaled_path_eq, tested_path_eq]
  rfl

private theorem theorem_e_iff : TheoremE ↔ Phi44.ApproxGaussianIBP.Stmt := by
  simp only [TheoremE, Phi44.ApproxGaussianIBP.Stmt, critical_law_well_defined_iff,
    critical_mobility_eq, critical_law_eq, gradient_closable_eq,
    grad_graph_eq, linear_part_eq, grad_domain_eq,
    in_slow_spectral_range_eq, mean_grad_eq, centred_field_eq]
  rfl

private theorem proposition_13_iff : Proposition13 ↔ Phi44.FiniteLengthStiffnessMobility.Stmt := by
  simp only [Proposition13, Phi44.FiniteLengthStiffnessMobility.Stmt, critical_objects_well_defined_iff,
    is_critical_langevin_iff, symbol_well_defined_iff,
    critical_mobility_eq, stiffness_eq, dyn_stiffness_at_eq,
    dyn_mobility_at_eq]

/-- Theorem D, Theorem E, and Proposition 1.3, in that order. -/
public theorem main : TheoremD ∧ TheoremE ∧ Proposition13 :=
  ⟨theorem_d_iff.mpr Phi44.Proofs.equilibriumDynamics,
    theorem_e_iff.mpr Phi44.Proofs.approxGaussianIBP,
    proposition_13_iff.mpr Phi44.Proofs.finiteLengthStiffnessMobility⟩

end Phi44Comparator.Dynamics
