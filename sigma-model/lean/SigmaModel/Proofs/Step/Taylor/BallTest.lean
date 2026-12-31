module

public import SigmaModel.Proofs.Step.WindowTail.Geometry
public import SigmaModel.Proofs.Tools.SpinJet.Algebra

/-! Transfer a pointwise rotation jet estimate to the tested output ball (L2086).
This adapts the unit-direction result in sigma-model,
SigmaModel/Proofs/Step/WindowTail/PlaneJets.lean. -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical

/-- A uniform bound for rotations on the finite read ball yields the anchored jet test.
Only the values of the directions in the ball contribute to the derivatives. -/
theorem smoothLe_of_ball_jet {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    (T : StepData) (Y : Lattice) {f : Config Lattice n → 𝕜} {N t : ℝ}
    (h : ∀ V : Config Lattice n,
      (∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball T.M' Y),
        ‖Periods.plane.diff V e‖ < 4 * T.u') → JetAt r t f V N)
    (hl : DependsOn f (Periods.plane.ball T.M' Y : Set Lattice))
    (ht : T.u' * (1 + 2 * (T.M' : ℝ)) ^ 8 ≤ t) (hu : 0 ≤ T.u') :
    Periods.plane.SmoothLe r T.u' Y (Periods.plane.bondsIn (Periods.plane.ball T.M' Y)) f
      ((r + 1 : ℝ) * N) := by
  refine ⟨fun V hV m A => (h V hV).1 m A, fun _ => N, by
    simp [Finset.sum_const, nsmul_eq_mul], ?_⟩
  intro m hm V hV A hA
  let P := Periods.plane.ball T.M' Y
  let A' : Fin m → Lattice → Skew n := fun j x => if x ∈ P then A j x else 0
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ T.u' * (1 + 2 * (T.M' : ℝ)) ^ 8).trans ht
  have hdir j x v :
      ‖Matrix.toEuclideanLin (A' j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ t * ‖v‖ := by
    by_cases hx : x ∈ P
    · have hd := Tools.graphDist_le_two_dist Periods.plane x Y
      rw [Tools.dist_symm] at hd
      have hdist := (WindowTail.ball_iff Y x _).mp hx
      have hsize : (Periods.plane.graphDist x Y : ℝ) ≤ 2 * T.M' := by linarith
      have hwt : T.u' * (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 ≤ t :=
        (mul_le_mul_of_nonneg_left (by gcongr) hu).trans ht
      calc
        _ ≤ (T.u' * (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8) * ‖v‖ := by
          simpa [A', hx] using hA j x v
        _ ≤ _ := mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
    · simp [A', hx]
      positivity
  have he : (fun z => f (rotateSpins A z V)) = fun z => f (rotateSpins A' z V) := by
    funext z
    apply hl
    intro x hx
    change x ∈ P at hx
    simp [rotateSpins, A', hx]
  rw [he]
  exact (h V hV).2 m hm A' hdir

end SigmaModel.ModelTaylorAux
