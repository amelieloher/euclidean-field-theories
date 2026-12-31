module

public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-! Fine path telescope for CutPredictionRows, P2:L3230–3234. -/

public section

namespace SigmaModel.Pred.Distance

open Compact ObsLoads

private theorem offset_bound (z : Lattice) (j : ℕ) (hj : j ≤ (Bg.coordinatePath z).length) :
    stepNorm (Bg.pathOffset z j) ≤ j := by
  induction j with
  | zero => simp [Bg.PathGeometry.offset_zero, stepNorm_zero]
  | succ j ih =>
    have hj' : j < (Bg.coordinatePath z).length := hj
    rw [Bg.PathGeometry.offset_succ z ⟨j, hj'⟩]
    refine (stepNorm_add_le _ _).trans ?_
    have hnorm (u : Fin 2 × Bool) : stepNorm (Bg.signedStep u) = 1 := by
      unfold Bg.signedStep
      change stepNorm (if u.2 = true then unitStep u.1 else -unitStep u.1) = 1
      split <;> simp [stepNorm_unit, stepNorm_neg]
    rw [hnorm]
    exact Nat.add_le_add_right (ih hj'.le) 1

private theorem step_exp_shift {g : Grid} (hg : g.Legal) {a : ℝ} (ha : 0 ≤ a)
    (x u Y : Lattice) {D : ℕ} (hD : stepNorm (x-u) ≤ D) :
    -a * stepNorm (g.liftIndex u-Y) ≤
      2*a + a*D/g.L - a * stepNorm (g.liftIndex x-Y) := by
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have h := (liftIndex_bounds g hg x u).1
  have hd : (stepNorm (g.liftIndex x-g.liftIndex u) : ℝ) ≤ D / g.L + 2 := by
    have hD' : (stepNorm (x-u) : ℝ) ≤ D := by exact_mod_cast hD
    rw [← sub_le_iff_le_add, le_div_iff₀ hL]
    nlinarith
  have ht := stepNorm_add_le (g.liftIndex x-g.liftIndex u) (g.liftIndex u-Y)
  rw [sub_add_sub_cancel] at ht
  have ht' : (stepNorm (g.liftIndex x-Y) : ℝ) ≤
      (stepNorm (g.liftIndex x-g.liftIndex u) : ℝ) + stepNorm (g.liftIndex u-Y) := by
    exact_mod_cast ht
  have hcombined : (stepNorm (g.liftIndex x-Y) : ℝ) ≤
      D / g.L + 2 + stepNorm (g.liftIndex u-Y) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcombined ha
  rw [mul_add, mul_add, ← mul_div_assoc] at hmul
  linarith

theorem prediction_path_difference {g : Grid} (hg : g.Legal)
    {a B : ℝ} (ha : 0 < a) (hB : 0 < B) {φ G}
    (hp : PlanePredictionBound g φ G a B) (x y Y : Lattice) :
    |g.liftP φ G y Y - g.liftP φ G x Y| ≤
      B / g.L * stepNorm (y-x) *
        Real.exp (2*a + a*stepNorm (y-x)/g.L - a*stepNorm (g.liftIndex x-Y)) := by
  let p := fun z => g.liftP φ G z Y
  let z := y-x
  let n := (Bg.coordinatePath z).length
  let v (j : ℕ) := x + Bg.pathOffset z j
  have hzero : v 0 = x := by simp [v, Bg.PathGeometry.offset_zero]
  have hend : v n = y := by simp [v, n, z, Bg.PathGeometry.offset_end]
  have hn : n = stepNorm z := Bg.PathGeometry.length_coordinatePath z
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  let b := B / g.L * Real.exp (2*a + a*(n : ℝ)/g.L - a*stepNorm (g.liftIndex x-Y))
  have hbound (j : ℕ) (hj : j ≤ n) (μ : Fin 2) :
      |p (v j + unitStep μ) - p (v j)| ≤ b := by
    have h := hp (v j) Y μ
    have h1 : |p (v j + unitStep μ) - p (v j)| ≤
        B / g.L * Real.exp (-a * stepNorm (g.liftIndex (v j)-Y)) := by
      rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hL]
      dsimp only [p]
      nlinarith [abs_nonneg (g.liftP φ G (v j) Y)]
    have hv : stepNorm (x-v j) ≤ n := by
      rw [show x-v j = -Bg.pathOffset z j by dsimp [v]; abel, stepNorm_neg]
      exact (offset_bound z j hj).trans hj
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (step_exp_shift hg ha.le x (v j) Y hv)) (by positivity))
  have hed (j : ℕ) (hj : j < n) : |p (v (j+1)) - p (v j)| ≤ b := by
    let μ := (Bg.coordinatePath z).get ⟨j,hj⟩
    have he : v (j+1) = v j + Bg.signedStep μ := by
      dsimp only [v, μ]
      rw [Bg.PathGeometry.offset_succ z ⟨j,hj⟩, add_assoc]
    by_cases hμ : μ.2 = true
    · have he' : v (j+1) = v j + unitStep μ.1 := by
        rw [he, Bg.signedStep, ite_eq_left hμ]
        rfl
      rw [he']
      exact hbound j hj.le μ.1
    · have he' : v (j+1) + unitStep μ.1 = v j := by
        rw [he, Bg.signedStep, ite_eq_right hμ]
        change v j + -unitStep μ.1 + unitStep μ.1 = v j
        abel
      rw [abs_sub_comm]
      simpa only [he'] using hbound (j+1) hj μ.1
  have htel : |p (v n)-p (v 0)| ≤ n * b := by
    rw [← Finset.sum_range_sub (fun j => p (v j)) n]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range n, b := Finset.sum_le_sum
        (fun j hj => hed j (Finset.mem_range.mp hj))
      _ = _ := by simp
  rw [hzero, hend] at htel
  change |p y-p x| ≤ _
  refine htel.trans_eq ?_
  dsimp only [b]
  rw [hn]
  unfold z
  ring

end SigmaModel.Pred.Distance
