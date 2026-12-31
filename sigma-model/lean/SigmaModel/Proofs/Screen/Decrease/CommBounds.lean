module
public import SigmaModel.Proofs.Screen.Decrease.Sources

/-! Identify the continuous lattice sources with the inverse-norm inputs (L6041–L6049). -/

public section
namespace SigmaModel.ScreenDecrease
open FormCalc

variable {n t w : ℕ}

theorem commTwo_inverse_eq (β r : ℝ) (X : Finset (Site t w))
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n) (η : Config (Site t w) n) :
    screenBoxInverse β r X (commTwoSource X f A) η =
      screenInverseSq (fun _ => r/√β)
        (cls (condLaw β X η)
          (fun q I => (screenCommForm (fun x y : X => f x y) (planeGen A.1 A.2) q I : ℂ))) := by
  rw [screenBoxInverse,boxCls,commTwoSource_box]

open Classical in
theorem commOne_source_eq (β : ℝ) (X D : Finset (Site t w))
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n) :
    (fun q I => (commOneSource β X f A (D : Set (Site t w)) q I : ℂ)) =
      fun q I => (↑(if (I 0).1 ∈ D then ∑ b ∈ planes n,
        screenBoxScore β X (planeGen b.1 b.2) (fun x => f x (I 0).1) q *
          rotField (screenComm (planeGen A.1 A.2) (planeGen b.1 b.2)) q (I 0).1 (I 0).2
        else 0) : ℂ) := by
  funext q I
  unfold commOneSource
  by_cases h : (I 0).1 ∈ D <;> simp [h]

end SigmaModel.ScreenDecrease
