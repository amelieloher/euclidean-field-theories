module

public import SigmaModel.Statements.Step.Poly
public import SigmaModel.Proofs.Step.Array.Newton

/-!
# The prediction Newton polynomial (L1787)

Its forward differences through order two match at the anchor, and its third
differences vanish identically.
-/

@[expose] public section

namespace SigmaModel.PredictionArray

noncomputable def remainder (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o r z : Lattice) : ℝ :=
  predArray g P o r z - predLinear g P o r z - predQuadratic g P o r z

/-- Forward lattice differences commute with evaluation in a function space. -/
theorem latticeDiff_apply {I E : Type*} [AddCommGroup E]
    (ds : List (Fin 2)) (F : Lattice → I → E) (x : Lattice) (i : I) :
    latticeDiff ds F x i = latticeDiff ds (fun y => F y i) x := by
  induction ds generalizing F with
  | nil => rfl
  | cons d ds ih => exact ih (fun y => F (y + unitStep d) - F y)

/-- Forward lattice differences commute with translations of the argument. -/
theorem latticeDiff_translate {E : Type*} [AddCommGroup E]
    (ds : List (Fin 2)) (F : Lattice → E) (x o : Lattice) :
    latticeDiff ds (fun y => F (o + y)) x = latticeDiff ds F (o + x) := by
  induction ds generalizing F with
  | nil => rfl
  | cons d ds ih =>
    simp only [latticeDiff, ← add_assoc]
    exact ih (fun y => F (y + unitStep d) - F y)

/-- Forward lattice differences commute with subtraction. -/
theorem latticeDiff_sub {E : Type*} [AddCommGroup E]
    (ds : List (Fin 2)) (F G : Lattice → E) (x : Lattice) :
    latticeDiff ds (fun y => F y - G y) x = latticeDiff ds F x - latticeDiff ds G x := by
  induction ds generalizing F G with
  | nil => rfl
  | cons d ds ih =>
    simp only [latticeDiff]
    rw [show (fun y => F (y + unitStep d) - G (y + unitStep d) - (F y - G y)) =
        (fun y => (F (y + unitStep d) - F y) - (G (y + unitStep d) - G y)) by
      funext y; abel]
    exact ih _ _

private noncomputable def quad (k a b c d e : ℝ) (x : Lattice) : ℝ :=
  k + a * x 0 + b * x 1 + c * ((x 0 : ℝ) * (x 0 - 1) / 2) +
    d * ((x 1 : ℝ) * (x 1 - 1) / 2) + e * x 0 * x 1

private theorem quad_first (k a b c d e : ℝ) (i : Fin 2) (x : Lattice) :
    latticeDiff [i] (quad k a b c d e) x =
      if i = 0 then a + c * x 0 + e * x 1 else b + d * x 1 + e * x 0 := by
  fin_cases i <;>
    simp [quad, latticeDiff, unitStep] <;> ring

private theorem quad_second (k a b c d e : ℝ) (i j : Fin 2) (x : Lattice) :
    latticeDiff [i, j] (quad k a b c d e) x =
      if i = j then (if i = 0 then c else d) else e := by
  change latticeDiff ([i] ++ [j]) _ _ = _
  rw [latticeDiff_append_single, quad_first, quad_first]
  fin_cases i <;> fin_cases j <;> simp [unitStep] <;> ring

private theorem quad_third (k a b c d e : ℝ) (i j l : Fin 2) (x : Lattice) :
    latticeDiff [i, j, l] (quad k a b c d e) x = 0 := by
  change latticeDiff ([i, j] ++ [l]) _ _ = _
  rw [latticeDiff_append_single, quad_second, quad_second, sub_self]

private theorem mixed_comm (F : Lattice → ℝ) (x : Lattice) :
    latticeDiff [1, 0] F x = latticeDiff [0, 1] F x := by
  simp only [latticeDiff]
  rw [show x + unitStep 0 + unitStep 1 = x + unitStep 1 + unitStep 0 by abel]
  abel

private noncomputable def newton (F : Lattice → ℝ) (o : Lattice) : Lattice → ℝ :=
  quad (F o) (latticeDiff [0] F o) (latticeDiff [1] F o) (latticeDiff [0, 0] F o)
    (latticeDiff [1, 1] F o) (latticeDiff [0, 1] F o)

private theorem newton_zero (F : Lattice → ℝ) (o : Lattice)
    (ds : List (Fin 2)) (hd : ds.length ≤ 2) :
    latticeDiff ds (newton F o) 0 = latticeDiff ds F o := by
  rcases ds with _ | ⟨i, ds⟩
  · simp [newton, quad, latticeDiff]
  rcases ds with _ | ⟨j, ds⟩
  · rw [newton, quad_first]
    fin_cases i <;> simp
  rcases ds with _ | ⟨l, ds⟩
  · rw [newton, quad_second]
    fin_cases i <;> fin_cases j <;> simp [mixed_comm]
  · simp at hd

private theorem remainder_eq (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o z : Lattice) :
    (fun r => remainder g P o r z) =
      fun r => P (o + r) (g.index o + z) - newton (fun y => P y (g.index o + z)) o r := by
  funext r
  simp only [remainder, predArray, predLinear, predQuadratic, newton, quad, Fin.sum_univ_two]
  ring

theorem remainder_zero (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o : Lattice) (ds : List (Fin 2)) (hd : ds.length ≤ 2) :
    latticeDiff ds (remainder g P o) 0 = 0 := by
  funext z
  rw [latticeDiff_apply, remainder_eq, latticeDiff_sub,
    latticeDiff_translate ds (fun y => P y (g.index o + z)) 0 o, add_zero,
    newton_zero _ _ _ hd, sub_self]
  rfl

theorem remainder_third (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o x : Lattice) (ds : List (Fin 2)) (hd : ds.length = 3) (z : Lattice) :
    latticeDiff ds (remainder g P o) x z =
      latticeDiff ds (fun y => P y (g.index o + z)) (o + x) := by
  rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩ <;> simp at hd
  subst ds
  rw [latticeDiff_apply, remainder_eq, latticeDiff_sub,
    latticeDiff_translate [a, b, d] (fun y => P y (g.index o + z)) x o, newton,
    quad_third, sub_zero]

end SigmaModel.PredictionArray
