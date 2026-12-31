module

public import SigmaModel.Proofs.Drift.OneStep.SchurFamily
public import SigmaModel.Proofs.Drift.OneStep.SchurDirectionLimits
public import SigmaModel.Proofs.Drift.OneStep.CoordinateComparison

/-!
# Linearity of the finite Schur derivative

L2387 and L2418. For fixed scalar precision the directional first
derivative is linear, including on a difference of two directions.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

theorem square_schur_direction_sub {φ : ℝ → ℝ} {L : ℕ} [NeZero L] (s : ℕ)
    (k v v' : Lattice → ℝ)
    (hk : Summable (fun x => |k x|)) (hv : Summable (fun x => |v x|))
    (hv' : Summable (fun x => |v' x|)) (x : Site (s+3) (s+3)) :
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let Q := driftAverageMatrix (ordinaryGrid φ L) P (squarePeriods s)
    IsUnit (Matrix.of (foldKernel P.lift P.proj (convKer k)) + Qᵀ*Q) →
    squareSchurDirection φ L s k v' 1 x - squareSchurDirection φ L s k v 1 x =
      squareSchurDirection φ L s k (v'-v) 1 x := by
  intro P Q hU
  let K : Fin 2 → Lattice → ℝ := ![v',v]
  let f (u : Fin 2 → ℝ) := squareSchur φ L s (scalarFamily k K u) 0 x
  let u : Fin 2 → ℝ := ![1,0]
  let w : Fin 2 → ℝ := ![0,1]
  have hK (j : Fin 2) : Summable (fun x => |K j x|) := by
    fin_cases j <;> first | exact hv' | exact hv
  have hU' : IsUnit (Matrix.of (foldKernel P.lift P.proj
      (convKer (scalarFamily k K 0))) + Qᵀ * Q) := by simpa [scalarFamily] using hU
  have hf := (square_schur_family_smooth s k K hk hK 0 0 x 1 hU').differentiableAt one_ne_zero
  have h₁ (t : ℝ) : f (0+t • u) = squareSchur φ L s (k+t • v') 0 x := by
    simp [f,scalarFamily,K,u,Fin.sum_univ_two]
  have h₂ (t : ℝ) : f (0+t • w) = squareSchur φ L s (k+t • v) 0 x := by
    simp [f,scalarFamily,K,w,Fin.sum_univ_two]
  have h₃ (t : ℝ) : f (0+t • (u-w)) = squareSchur φ L s (k+t • (v'-v)) 0 x := by
    have he : scalarFamily k K (0+t • (u-w)) = k+t • (v'-v) := by
      funext z
      simp [scalarFamily,K,u,w,Fin.sum_univ_two]
      ring
    simp only [f, he]
  have he := line_deriv_sub_direction f 0 u w hf
  rw [funext h₁, funext h₂, funext h₃] at he
  simpa only [squareSchurDirection, iteratedDeriv_one] using he

end SigmaModel.DriftMapOneStepBounds
