module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Partition.Torus
import Phi44Eps.Proofs.S16.Laws.Matrices

/-!
# The density of `η`

Paper `paper/phi44eps.tex`, e.obs.law (line 6030). The target is `obsEtaDensity`: the case `r = s₀` of the density of an observation (Lemma 9.7(i)), with `θ Σ_R = D_{s₀,R}`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix ContDiff

namespace Phi44Eps.Proofs

/-- **The density of `η`** (`Phi44Eps.ObsEtaDensity.Stmt`, line 6030). -/
theorem obsEtaDensity : Phi44Eps.ObsEtaDensity.Stmt := by
  intro M hM R h hb
  have hg := hM.param
  have hZ (η : M.Fld) : 0 < torusZ M.N M.ε M.g M.lam M.s₀ η := ObsEnergy.torusZ_pos hg.1 _ _ _ η
  have hS : (M.window M.s₀ R).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hb.lt
  have hT := ObsEnergy.torusZTop_pos (N := M.N) hg.1 M.ε M.lam R h
  have hdet : 0 < ((2 * Real.pi) • M.window M.s₀ R).det := (hS.smul (by positivity : (0 : ℝ) < 2 * Real.pi)).det_pos
  refine ⟨?_, hZ, (torusZTop M.N M.ε M.g M.lam R h)⁻¹ * (√((2 * Real.pi) • M.window M.s₀ R).det)⁻¹, by positivity, ?_⟩
  · have h1 := (torusPartitionFunction M.N M.ε M.g M.lam M.s₀ hM.ε_nonneg hM.ε_le hg hM.s₀_pos).1
    have h2 : torusZ M.N M.ε M.g M.lam M.s₀ = fun η => Real.exp (torusLogZ M.N M.ε M.g M.lam M.s₀ η) := funext fun η => (Real.exp_log (hZ η)).symm
    rw [h2]
    exact h1.exp
  · refine (ObsEnergy.torusObsLaw_eq_gibbsMeasure hg.1 M.ε M.lam M.s₀ R h hS).trans ?_
    rw [gibbsMeasure, M.θ_smul_mobility (ObsLaws.θ_pos hM).ne']
    congr 1
    funext η
    have hpos : 0 < torusZ M.N M.ε M.g M.lam M.s₀ η / torusZTop M.N M.ε M.g M.lam R h * gaussianDensity (torusWindowMatrix M.N M.ε M.s₀ R) h η :=
      mul_pos (div_pos (hZ η) hT) (ObsEnergy.gaussianDensity_pos hS h η)
    rw [Phi44Eps.observationEnergy, neg_neg, Real.exp_log hpos, gaussianDensity]
    have e : -((η - h) ⬝ᵥ ((torusWindowMatrix M.N M.ε M.s₀ R)⁻¹ *ᵥ (η - h))) / 2 = -(1 / 2 * ((η - h) ⬝ᵥ ((M.window M.s₀ R)⁻¹ *ᵥ (η - h)))) := by
      change -((η - h) ⬝ᵥ ((M.window M.s₀ R)⁻¹ *ᵥ (η - h))) / 2 = _
      ring
    rw [e]
    congr 1
    change _ / _ * ((√((2 * Real.pi) • M.window M.s₀ R).det)⁻¹ * _) = _
    ring

end Phi44Eps.Proofs
