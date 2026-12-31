module

public import SigmaModel.Statements.Tilt.Paths
public import SigmaModel.Proofs.Tilt.Windows.Balls
public import SigmaModel.Proofs.Tilt.PathGain.Ancestors

/-!
# `TiltAnchorWindows.proof` (P2:L5737–5757)

The anchor window of `x` consists of the ancestors of the offsets placed about `L^j x`. Each of
them lies within twice the offset radius of `x`, uniformly in the period and the depth.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel

theorem TiltAnchorWindows.proof : TiltAnchorWindows.Stmt := by
  intro A _
  refine ⟨2 * (2 * offsetRadius A), (2 * (2 * offsetRadius A) + 1) ^ 2, ?_⟩
  intro s hs j hj
  let := s.levelNeZero hs true (Fin.last s.J)
  intro R B
  have hdepth : s.J - (Cal.levelAt s j hj).val = j := by
    change s.J - (s.J - j) = j
    omega
  refine TiltAnchorWindows.bounds_of_near (R := R) (r := 2 * offsetRadius A) B
    fun x y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  have hbox : a ∈ offsetBox (offsetRadius A) := by
    have h : max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs ≤ offsetRadius A :=
      Finset.le_sup (f := fun a : Site 0 0 =>
        max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs) ha
    have h1 : a.1.valMinAbs.natAbs ≤ offsetRadius A := (le_max_left _ _).trans h
    have h2 : a.2.valMinAbs.natAbs ≤ offsetRadius A := (le_max_right _ _).trans h
    have h1' : (show ℤ from a.1).natAbs ≤ offsetRadius A := h1
    have h2' : (show ℤ from a.2).natAbs ≤ offsetRadius A := h2
    exact (PathBoxes.mem_offsetBox_iff (offsetRadius A) (show ℤ from a.1)
      (show ℤ from a.2)).mpr ⟨by omega, by omega⟩
  have key := TiltPathGain.ancestor_placed_dist s hs (Cal.levelAt s j hj) x hbox
  rw [hdepth] at key
  exact key

end SigmaModel
