module

public import SigmaModel.Proofs.Drift.OneStep.SquareTimeSmooth
public import SigmaModel.Proofs.Drift.OneStep.SchurDirectionLimits
import SigmaModel.Proofs.Drift.OneStep.SchurFamily
import SigmaModel.Proofs.Drift.OneStep.QuadraticPathJet
import SigmaModel.Proofs.Drift.MapRegularity.CovarianceFold

/-!
# Finite scalar coefficients along the actual time path

L2387–L2408. The first Schur coefficient is the directional
derivative in K¹; its second coefficient separates the K² direction
from the curvature in K¹.
-/

public section

open Filter
open scoped ENNReal Topology Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity FreeStep

private theorem scalar_two_coordinates (k v w : Lattice → ℝ) (a b : ℝ) :
    scalarFamily k (![v,w] : Fin 2 → Lattice → ℝ) ![a,b] = k + a • v + b • w := by
  funext x
  simp [scalarFamily, Fin.sum_univ_two, add_assoc]

theorem finite_schur_quadratic_path {φ : ℝ → ℝ} {L : ℕ} [NeZero L] (s : ℕ)
    (k v w : Lattice → ℝ) (hk : Summable (fun x => |k x|))
    (hv : Summable (fun x => |v x|)) (hw : Summable (fun x => |w x|))
    (y : Site (s+3) (s+3)) :
    let P := Periods.square (L * (s+3)) (L * (s+3))
    let V := squarePeriods s
    let Q := driftAverageMatrix (ordinaryGrid φ L) P V
    IsUnit (Matrix.of (foldKernel P.lift P.proj (convKer k)) + Qᵀ * Q) →
    let S (t : ℝ) := squareSchur φ L s (k + t • v + t^2 • w) 0 y
    ContDiffAt ℝ 2 S 0 ∧
      deriv S 0 = squareSchurDirection φ L s k v 1 y ∧
      iteratedDeriv 2 S 0 / 2 =
        squareSchurDirection φ L s k w 1 y + squareSchurDirection φ L s k v 2 y / 2 := by
  intro P V Q hU S
  let K : Fin 2 → Lattice → ℝ := ![v,w]
  let f (u : Fin 2 → ℝ) := squareSchur φ L s (scalarFamily k K u) 0 y
  let u : Fin 2 → ℝ := ![1,0]
  let z : Fin 2 → ℝ := ![0,1]
  have hU' : IsUnit
      (Matrix.of (foldKernel P.lift P.proj (convKer (scalarFamily k K 0))) + Qᵀ * Q) := by
    simpa [scalarFamily] using hU
  have hK (j : Fin 2) : Summable (fun x => |K j x|) := by
    fin_cases j
    · exact hv
    · exact hw
  have hf : ContDiffAt ℝ 2 f 0 := square_schur_family_smooth s k K hk hK 0 0 y 2 hU'
  have he (t : ℝ) : S t = f (0 + t • u + t^2 • z) := by
    have h : (0 : Fin 2 → ℝ) + t • u + t^2 • z = ![t,t^2] := by
      funext j
      fin_cases j <;> simp [u,z]
    simp only [h, f, K, scalar_two_coordinates, S]
  have hv' (t : ℝ) : f (0 + t • u) = squareSchur φ L s (k+t • v) 0 y := by
    have h : (0 : Fin 2 → ℝ) + t • u = ![t,0] := by
      funext j
      fin_cases j <;> simp [u]
    simp only [h, f, K, scalar_two_coordinates, zero_smul, add_zero]
  have hw' (t : ℝ) : f (0 + t • z) = squareSchur φ L s (k+t • w) 0 y := by
    have h : (0 : Fin 2 → ℝ) + t • z = ![0,t] := by
      funext j
      fin_cases j <;> simp [z]
    simp only [h, f, K, scalar_two_coordinates, zero_smul, add_zero]
  have hS : ContDiffAt ℝ 2 S 0 := by
    rw [funext he]
    have h := (quadratic_path_jets (0 : Fin 2 → ℝ) u z).1
    change ContDiffAt ℝ 2 (f ∘ fun t : ℝ => 0+t • u+t^2 • z) 0
    exact (show ContDiffAt ℝ 2 f ((fun t : ℝ => 0+t • u+t^2 • z) 0) by simpa using hf).comp 0 h
  refine ⟨hS, ?_, ?_⟩
  · rw [funext he, quadratic_path_first f 0 u z hf, funext hv']
    rw [squareSchurDirection, iteratedDeriv_one]
  · rw [funext he, quadratic_path_second f 0 u z hf, funext hv', funext hw']
    simp only [squareSchurDirection, iteratedDeriv_one]
    ring

end SigmaModel.DriftMapOneStepBounds
