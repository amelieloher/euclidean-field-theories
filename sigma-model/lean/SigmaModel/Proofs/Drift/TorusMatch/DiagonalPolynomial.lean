module

public import SigmaModel.Proofs.Drift.TorusMatch.OuterPolynomial
public import SigmaModel.Proofs.Drift.Ward.Jets
import all SigmaModel.Proofs.Drift.TorusMatch.OuterPolynomial
import SigmaModel.Proofs.Drift.FiniteJoint.Chart

/-!
# Extracting homogeneous tensor entries from scalar value estimates,
L2240 and L2302
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates DriftWard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The diagonal of an m-linear form has degree at most m on each
affine line. -/
theorem diagonalTerm_curve {m : ℕ} (A : E [×m]→L[ℝ] ℝ) (x v : E) :
    ParameterCurve m (fun t : ℝ => diagonalTerm A (x+t • v)) := by
  have h (t : ℝ) : A (fun _ => x+t • v) =
      ∑ s : Finset (Fin m), A (s.piecewise (fun _ => x) (fun _ => t • v)) :=
    A.toMultilinearMap.map_add_univ (fun _ => x) (fun _ => t • v)
  have he (s : Finset (Fin m)) (t : ℝ) :
      A (s.piecewise (fun _ => x) (fun _ => t • v)) =
        (∏ i : Fin m, if i ∈ s then 1 else t) *
          A (s.piecewise (fun _ => x) (fun _ => v)) := by
    rw [← smul_eq_mul,← A.map_smul_univ]
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise,hi]
  unfold diagonalTerm
  simp_rw [h,he,Finset.sum_div]
  apply curve_sum
  intro s _
  have hc (i : Fin m) :
      ParameterCurve 1 (fun t : ℝ => if i ∈ s then 1 else t) := by
    by_cases hi : i ∈ s
    · simpa [hi] using curve_const 1 1
    · rw [show (fun t : ℝ => if i ∈ s then 1 else t) = id by funext t; simp [hi]]
      exact curve_id
  have hp := curve_prod Finset.univ (fun _ : Fin m => 1)
    (fun i t => if i ∈ s then 1 else t) (fun i _ => hc i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hp
  have hq := curve_mul hp (curve_const (A (s.piecewise (fun _ => x) (fun _ => v)) /
    m.factorial) 0)
  simpa only [Nat.add_zero,mul_div_assoc] using hq

variable {X Y : Type} [Fintype Y] {d : ℕ}

end SigmaModel.DriftTorusMatch
