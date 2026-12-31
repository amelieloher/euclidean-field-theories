module

public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Proofs.Geom.Sampling.Grid
public import SigmaModel.Proofs.Stiff.JetStep.Torus
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Integer lifts for DelCompactProfileEnergy
P2:L3978–3990. Lift relative to the reference face, including translated profiles.
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

open Del Sampling

noncomputable section

variable {R : ℕ}

def faceLift (p x : Site R R) : Lattice :=
  ![(x.1 - p.1).valMinAbs, (x.2 - p.2).valMinAbs]

def faceProject (p : Site R R) (z : Lattice) : Site R R :=
  p + (Periods.square R R).proj z

def faceCentre (offset : E2) : E2 := offset - faceSite (0, 0)

theorem faceOffset_sub (p x : Site R R) (offset : E2) :
    faceOffset p x - offset = latticeVector (faceLift p x) - faceCentre offset := by
  ext j
  fin_cases j <;> simp [faceOffset, faceSite, faceLift, latticeVector, faceCentre] <;> ring

theorem faceProject_lift (p x : Site R R) : faceProject p (faceLift p x) = x := by
  ext <;> simp [faceProject, faceLift, Periods.square, ZMod.coe_valMinAbs, Prod.fst_add,
    Prod.snd_add, add_sub_cancel]

theorem faceLift_injective (p : Site R R) : Function.Injective (faceLift p) :=
  Function.LeftInverse.injective (faceProject_lift p)

private theorem valMinAbs_cast_of_small [NeZero R] (z : ℤ) (hz : 2 * z.natAbs < R) :
    (z : ZMod R).valMinAbs = z :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by constructor <;> omega⟩

theorem faceLift_project [NeZero R] (p : Site R R) (z : Lattice) (hz : 2 * stepNorm z < R) :
    faceLift p (faceProject p z) = z := by
  have h (j : Fin 2) : 2 * (z j).natAbs < R := by
    have hz' : (z j).natAbs ≤ stepNorm z := by
      fin_cases j <;> simp [stepNorm]
    omega
  funext j
  fin_cases j <;>
    simp [faceProject, faceLift, Periods.square, Prod.fst_add, Prod.snd_add,
      valMinAbs_cast_of_small _ (h _)]

theorem faceLift_stepNorm (p x : Site R R) : stepNorm (faceLift p x) = siteDist x p := by rfl

theorem latticeVector_norm_le_stepNorm (z : Lattice) : ‖latticeVector z‖ ≤ stepNorm z := by
  calc
    ‖latticeVector z‖ ≤ |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [latticeVector, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg (z 0 : ℝ)) (abs_nonneg (z 1 : ℝ)),
        sq_abs (z 0 : ℝ), sq_abs (z 1 : ℝ)]
    _ = stepNorm z := by simp [stepNorm, Nat.cast_natAbs, Int.cast_abs]

theorem stepNorm_le_twice_latticeVector (z : Lattice) :
    (stepNorm z : ℝ) ≤ 2 * ‖latticeVector z‖ := by
  have h (i : Fin 2) : |(z i : ℝ)| ≤ ‖latticeVector z‖ := by
    simpa [latticeVector, Real.norm_eq_abs] using PiLp.norm_apply_le (latticeVector z) i
  simpa only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, two_mul] using
    add_le_add (h 0) (h 1)

theorem faceCentre_norm_le {offset : E2} (hoff : ‖offset‖ ≤ 1) :
    ‖faceCentre offset‖ ≤ 2 := by
  have hp : ‖faceSite (0, 0)‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, faceSite]
  exact (norm_sub_le _ _).trans (by linarith)

theorem faceLift_stepNorm_le {p x : Site R R} {offset : E2} (hoff : ‖offset‖ ≤ 1) :
    (stepNorm (faceLift p x) : ℝ) ≤ 2 * (‖faceOffset p x - offset‖ + 2) := by
  have h := norm_sub_le (latticeVector (faceLift p x) - faceCentre offset) (-faceCentre offset)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, ← faceOffset_sub] at h
  linarith [stepNorm_le_twice_latticeVector (faceLift p x), faceCentre_norm_le hoff]

theorem faceProject_add (p : Site R R) (z d : Lattice) :
    faceProject p (z + d) = faceProject p z + (Periods.square R R).proj d := by
  simp [faceProject, add_assoc]

theorem liftStep (x y : Site R R) :
    (Periods.square R R).proj (faceLift x y) = y - x := by
  have h := faceProject_lift x y
  exact eq_sub_of_add_eq (by simpa [faceProject, add_comm] using h)

theorem nearby_faceOffset [NeZero R] {p x y : Site R R}
    (h : 2 * (siteDist x p + siteDist x y) < R) (offset : E2) :
    ‖(faceOffset p x - offset) - (faceOffset p y - offset)‖ ≤ siteDist x y := by
  have hp : faceProject p (faceLift p x + faceLift x y) = y := by
    rw [faceProject_add, faceProject_lift, liftStep, add_comm x, sub_add_cancel]
  have hsum : 2 * stepNorm (faceLift p x + faceLift x y) < R := by
    have hh : stepNorm (faceLift p x + faceLift x y) ≤
        stepNorm (faceLift p x) + stepNorm (faceLift x y) := by
      simp only [stepNorm, Pi.add_apply]
      omega
    rw [faceLift_stepNorm, faceLift_stepNorm, Bg.PathGeometry.dist_comm y x] at hh
    omega
  have hy : faceLift p y = faceLift p x + faceLift x y := by
    calc
      faceLift p y = faceLift p (faceProject p (faceLift p x + faceLift x y)) :=
        congrArg (faceLift p) hp.symm
      _ = _ := faceLift_project _ _ hsum
  rw [faceOffset_sub, faceOffset_sub, hy, latticeVector_add,
    show ∀ a b c : E2, a - c - (a + b - c) = -b from fun a b c => by abel,
    norm_neg]
  simpa only [faceLift_stepNorm, Bg.PathGeometry.dist_comm y x] using
    latticeVector_norm_le_stepNorm (faceLift x y)

end
end SigmaModel.DelCompactProfileEnergy
