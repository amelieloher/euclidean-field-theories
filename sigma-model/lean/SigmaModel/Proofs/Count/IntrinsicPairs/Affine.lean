module

public import SigmaModel.Defs.Obs.Class

/-! # Affine normalization along both axes (L6913–L6919)

The second affine test follows from the first using a quarter turn.
This adapts the proof for `CountSmallTermPair`.
-/

public section

namespace SigmaModel.CountIntrinsicPairs

/-- The quarter turn carrying the second coordinate to the first transports the affine test. -/
theorem affine_axis_turn {n r M : ℕ} {u s δ κ : ℝ} {D : BulkPart ℝ n}
    {sym : Finset (Bool × Bool × Bool)} (hs : (true, false, true) ∈ sym)
    (hD : D.IsRegular sym r M u s δ κ) (o : Lattice)
    (P : Finset Lattice) (X : Finset (EdgeOf Lattice))
    {e v : Amb n} (h : IsFrame e v) (μ : Fin 2) :
    iteratedDeriv 2 (fun t : ℝ =>
      D.smooth o P X (fun x => tilt h (t * (x μ - o μ : ℤ)))) 0 = 0 := by
  fin_cases μ
  · exact (hD.affine o P X e v h).2
  · let g : Bool × Bool × Bool := (true, false, true)
    let o' := symMap g o
    let P' := P.image (symMap g)
    let X' := X.image (symEdge g)
    have h' := (hD.affine o' P' X' e v h).2
    have he (x : Lattice) : symMap g x 0 = x 1 := rfl
    have hfun : (fun t : ℝ =>
        D.smooth o' P' X' (fun x => tilt h (t * (x 0 - o' 0 : ℤ)))) =
      fun t : ℝ => D.smooth o P X (fun x => tilt h (t * (x 1 - o 1 : ℤ))) := by
      funext t
      have hrot := (hD.square g hs o P X
        (fun x => tilt h (t * (x 0 - o' 0 : ℤ)))).1
      simpa only [he, o', P', X'] using hrot
    rw [hfun] at h'
    exact h'

end SigmaModel.CountIntrinsicPairs
