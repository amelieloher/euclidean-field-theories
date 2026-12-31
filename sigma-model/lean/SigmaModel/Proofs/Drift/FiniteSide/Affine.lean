module

public import SigmaModel.Defs.Obs.Class

/-!
# The two affine tests in `DriftFiniteSide`

The ordinary grid has both axis symmetries. Its affine normalization in
L2664 is available along either axis, through the exchange of coordinates.
-/

public section

namespace SigmaModel.DriftFiniteSide

theorem bulk_affine_axis {n M : ℕ} {u s δ κ : ℝ} {D : BulkPart ℝ n}
    (hD : D.IsRegular Finset.univ 8 M u s δ κ) (o : Lattice)
    (P : Finset Lattice) (X : Finset (EdgeOf Lattice))
    {e v : Amb n} (h : IsFrame e v) (μ : Fin 2) :
    iteratedDeriv 2 (fun t : ℝ =>
      D.smooth o P X (fun x => tilt h (t * (x μ - o μ : ℤ)))) 0 = 0 := by
  fin_cases μ
  · exact (hD.affine o P X e v h).2
  · let g : Bool × Bool × Bool := (true, false, false)
    let o' := symMap g o
    let P' := P.image (symMap g)
    let X' := X.image (symEdge g)
    have h' := (hD.affine o' P' X' e v h).2
    have he (x : Lattice) : symMap g x 0 = x 1 := rfl
    have hfun : (fun t : ℝ =>
        D.smooth o' P' X' (fun x => tilt h (t * (x 0 - o' 0 : ℤ)))) =
      fun t : ℝ => D.smooth o P X (fun x => tilt h (t * (x 1 - o 1 : ℤ))) := by
      funext t
      have hrot := (hD.square g (Finset.mem_univ g) o P X
        (fun x => tilt h (t * (x 0 - o' 0 : ℤ)))).1
      simpa only [he, o', P', X'] using hrot
    rw [hfun] at h'
    exact h'

end SigmaModel.DriftFiniteSide
