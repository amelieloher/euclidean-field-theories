module

public import SigmaModel.Proofs.Step.Taylor.GatherSum
public import SigmaModel.Proofs.Step.Taylor.EnergyGather
public import SigmaModel.Proofs.Step.Taylor.PolyRestore

/-! Gathering the nominal family and its finite read set (ModelTaylor, L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical

/-- The central nominal key is the constant plus the gathered energy and gathered polynomial. -/
theorem nominal_gather_eq {n : ℕ} (R : Restoration ℝ n) (d c : ℝ)
    (Y : Lattice) (V : Config Lattice n) :
    (R.nominal d c).gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
      (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V =
    d + c * R.energyRaw.gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
      (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V +
      (R.polyRaw (R.b + c)).gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
        (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V := by
  rw [gather_ball, gather_ball, gather_ball]
  simp only [Restoration.nominal, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [ite_and, Finset.sum_ite_eq']

/-- Agreement on the ball gives agreement of the clipped fields. -/
theorem clipped_depends {n : ℕ} (X : StepData) (Y : Lattice)
    {V W : Config Lattice n} (h : ∀ x ∈ Periods.plane.ball X.M' Y, V x = W x) :
    clipped X Y V = clipped X Y W := by
  have hY : Y ∈ Periods.plane.ball X.M' Y :=
    (WindowTail.ball_iff Y Y _).mpr (by
      rw [FormalContraction.plane_dist_eq, sub_self]
      simp [euclNorm])
  funext x
  by_cases hx : x ∈ Periods.plane.ball X.M' Y <;> simp [clipped, hx, h, hY]

theorem legs_depends {n : ℕ} (X : StepData) (Y : Lattice)
    {V W : Config Lattice n} (h : ∀ x ∈ Periods.plane.ball X.M' Y, V x = W x) :
    X.legs Y V 0 = X.legs Y W 0 := by
  have he := clipped_depends X Y h
  funext l
  cases l with
  | pole =>
    change (V Y : Amb n) = W Y
    rw [← clipped_anchor X Y V, ← clipped_anchor X Y W, he]
  | noise x => rfl
  | out x => rw [clipped_leg, clipped_leg, he]

/-- The gathered nominal family reads only the output in the tested ball. -/
theorem nominal_depends {n : ℕ} (R : Restoration ℝ n) (X : StepData)
    (hs : R.sym = X.sym) (hM : R.M = X.M')
    (hs' : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (hg : 0 < X.eps) {σ N : ℝ} (hσ : 0 ≤ σ)
    (ha : InBox (fun _ => σ) (fun _ => N) R.poly) (d c : ℝ) (Y : Lattice) :
    DependsOn (fun V => (R.nominal d c).gather Periods.plane R.M Y
      (Periods.plane.ball R.M Y) (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V)
      (Periods.plane.ball X.M' Y : Set Lattice) := by
  intro V W h
  have hclip := clipped_depends X Y h
  have hlegs := legs_depends X Y h
  dsimp only
  rw [nominal_gather_eq, nominal_gather_eq, gathered_energy_finite R X hs hM,
    gathered_energy_finite R X hs hM, hclip,
    gathered_poly_eval R X (R.b + c) Y V hM hs' hg hσ ha,
    gathered_poly_eval R X (R.b + c) Y W hM hs' hg hσ ha]
  simp only [originLegs, hlegs]

end SigmaModel.ModelTaylorAux
