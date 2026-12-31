module

public import SigmaModel.Proofs.Spin.Contraction.PredictionRows
public import SigmaModel.Statements.Obs.Scalar

/-!
# Cancelling constants in mean differences

L3332 and L3443. Prediction reproduces constants. Centering the output
field at the block of a fine site gives the nearest-neighbour mean bound.
-/

public section

namespace SigmaModel.SpinContraction

open scoped Matrix

/-- Periodization retains the mass of an absolutely summable row. -/
theorem folded_mass {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    (P : Periods X) (Q : Periods Y) (p : Lattice → Lattice → ℝ)
    (_hp : ∀ x, Summable (fun y => ‖p x y‖))
    (hm : ∀ x, HasSum (p x) 1) (x : X) :
    (∑ y, foldKernel P.lift Q.proj p x y) = 1 := by
  calc
    (∑ y, foldKernel P.lift Q.proj p x y) = ∑' y : Y, foldKernel P.lift Q.proj p x y :=
      (tsum_fintype _).symm
    _ = 1 := by
      unfold foldKernel
      exact ((hm (P.lift x)).tsum_fiberwise Q.proj).tsum_eq

/-- Centering a field by a vector leaves the difference of two mass-one rows intact. -/
theorem row_difference_center {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : I → ℝ) (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1)
    (w : I → E) (v : E) :
    (∑ y, p y • w y) - (∑ y, q y • w y) =
      (∑ y, p y • (w y - v)) - (∑ y, q y • (w y - v)) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, hq, one_smul]
  abel

end SigmaModel.SpinContraction
