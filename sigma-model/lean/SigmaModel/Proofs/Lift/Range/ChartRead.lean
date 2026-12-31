module

public import SigmaModel.Defs.Lift.Chart
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Sitewise chart readout and differential locality for LiftUncutRange, L4012–L4016. -/

public section

namespace SigmaModel.LiftRange

variable {X Y : Type} {n : ℕ}

theorem project_eq {e : Sph n} {z z' : X × Fin n → ℝ} (x : X)
    (h : ∀ j, z (x, j) = z' (x, j)) :
    spinChartProject e z x = spinChartProject e z' x := by
  unfold spinChartProject
  congr 2
  exact congrArg (WithLp.toLp 2) (funext h)

variable [Fintype X] [Fintype Y] (D : LiftChart X Y n)

omit [Fintype X] [Fintype Y] in
theorem clip_eq {V V' : Config Y n} {z z' : X × Fin n → ℝ} (x : X)
    (hV : V (D.parent x) = V' (D.parent x)) (hz : ∀ j, z (x, j) = z' (x, j)) :
    D.clip V z x = D.clip V' z' x := by
  unfold LiftChart.clip
  rw [hV, project_eq x hz]

omit [Fintype X] [Fintype Y] in
theorem read_eq {V V' : Config Y n} {z z' : X × Fin n → ℝ} (x : X)
    (hV : V (D.parent x) = V' (D.parent x)) (hz : ∀ j, z (x, j) = z' (x, j)) :
    D.read V z x = D.read V' z' x := by
  unfold LiftChart.read
  rw [hV, project_eq x hz]

omit [Fintype X] [Fintype Y] in
theorem openRead_eq {V V' : Config Y n} {z z' : X × Fin n → ℝ} (x : X)
    (hV : V (D.parent x) = V' (D.parent x)) (hz : ∀ j, z (x, j) = z' (x, j)) :
    D.openRead V z x = D.openRead V' z' x := by
  unfold LiftChart.openRead
  rw [hV, project_eq x hz]

omit [Fintype X] [Fintype Y] in
theorem coordinates_eq {q q' : Config X n} {V V' : Config Y n}
    (i : X × Fin n) (hq : q i.1 = q' i.1) (hV : V (D.parent i.1) = V' (D.parent i.1)) :
    D.coordinates q V i = D.coordinates q' V' i := by
  simp [LiftChart.coordinates, hq, hV]

omit [Fintype Y] in
/-- The open chart differential reads only the receiving fibre, including at points where
the totalized differential is zero. -/
theorem openRead_fderiv_eq (x : X) {V V' : Config Y n} {z z' w w' : X × Fin n → ℝ}
    (hV : V (D.parent x) = V' (D.parent x))
    (hz : ∀ j, z (x, j) = z' (x, j)) (hw : ∀ j, w (x, j) = w' (x, j)) :
    fderiv ℝ (fun y => D.openRead V y x) z w =
      fderiv ℝ (fun y => D.openRead V' y x) z' w' := by
  let F := fun y => D.openRead V y x
  have hf : (fun y => D.openRead V' y x) = F := by
    funext y
    exact openRead_eq D x hV.symm fun _ => rfl
  rw [hf]
  change fderiv ℝ F z w = fderiv ℝ F z' w'
  have hshift : (fun a => F (a + (z' - z))) = F := by
    funext a
    exact openRead_eq D x rfl fun j => by simp [hz]
  have hd : fderiv ℝ F z = fderiv ℝ F z' := by
    have he := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (z' - z) (x := z)
    rw [hshift, show z + (z' - z) = z' by abel] at he
    exact he
  rw [hd]
  by_cases hdiff : DifferentiableAt ℝ F z'
  · have hline : HasDerivAt (fun t : ℝ => z' + t • (w - w')) (w - w') 0 := by
      simpa only [id_eq, zero_add, one_smul, Pi.add_def] using
        (hasDerivAt_const (x := (0 : ℝ)) z').add
          ((hasDerivAt_id (0 : ℝ)).smul_const (w - w'))
    have he : (fun t : ℝ => F (z' + t • (w - w'))) = fun _ : ℝ => F z' := by
      funext t
      exact openRead_eq D x rfl fun j => by simp [hw]
    have ha : HasFDerivAt F (fderiv ℝ F z') (z' + (0 : ℝ) • (w - w')) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hder := ha.comp_hasDerivAt 0 hline
    change HasDerivAt (fun t : ℝ => F (z' + t • (w - w')))
      (fderiv ℝ F z' (w - w')) 0 at hder
    rw [he, map_sub] at hder
    exact sub_eq_zero.mp (hder.unique (hasDerivAt_const 0 (F z')))
  · simp [fderiv_zero_of_not_differentiableAt hdiff]

end SigmaModel.LiftRange

