module

public import SigmaModel.Proofs.Step.WindowRetained.OutputRead
public import SigmaModel.Proofs.Step.WindowRetained.PaddedRegion
public import SigmaModel.Proofs.Step.Tail.SampleChart
public import SigmaModel.Proofs.Step.FormalContraction.Adapted

/-! Tested output-spin paths have polynomial jets on the finite read set,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

/-- Copying the pole outside the gather ball keeps every tested spin derivative
within a polynomial size independent of the padded region. -/
theorem extended_spin_scale (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (Y : Lattice) (V : Config Lattice n)
      (m : ℕ) (A : Fin m → Lattice → Skew n), m ≤ 8 →
      0 ≤ X₀.u' → X₀.u' ≤ 1 →
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X₀.u'*(1+(Periods.plane.graphDist x Y:ℝ))^8*‖v‖) →
      ∀ y, LiftFlatScore.JetAt 8 (fun z =>
        (constantExtension (Periods.plane.ball X₀.M' Y) Y (rotateSpins A z V) y : Amb n))
        0 (C*(1+2*(X₀.M':ℝ))^64) := by
  obtain ⟨C,hC,hparent⟩ := StepTail.parent_path_budget n
  refine ⟨C,hC,?_⟩
  intro X₀ Y V m A hm hu hu' hA y
  let P := Periods.plane.ball X₀.M' Y
  let D := 1+2*(X₀.M':ℝ)
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) X₀.M']
  have hbound (x : Lattice) (hx : x ∈ P) :
      LiftFlatScore.JetAt 8 (fun z => (rotateSpins A z V x : Amb n)) 0 (C*D^64) := by
    have hd := Tools.graphDist_le_two_dist Periods.plane x Y
    rw [Tools.dist_symm Periods.plane x Y] at hd
    have hxy := (WindowTail.ball_iff Y x X₀.M').mp hx
    apply hparent A V x D X₀.u' hm hD hu hu'
    intro i v
    refine (hA i x v).trans ?_
    gcongr
    dsimp [D]
    linarith
  have hY : Y ∈ P := by
    apply (WindowTail.ball_iff Y Y X₀.M').mpr
    rw [FormalContraction.plane_dist_eq,sub_self]
    simp [euclNorm]
  by_cases hy : y ∈ P
  · simpa only [constantExtension, P, ite_eq_left hy] using hbound y hy
  · simpa only [constantExtension, P, ite_eq_right hy] using hbound Y hY

end SigmaModel.WindowRetained
