module

public import SigmaModel.Defs.JoinCont.Cut
public import SigmaModel.Proofs.Geom.Energy.Metric

/-!
Pointwise facts on the rational chart `joinChartProfile`, used for `JoinContNearLinear`,
P2:L4129, L4137–4141 (C4): unit length, the value at multiplier zero, smoothness off
the common zero of the two arguments, and the explicit energy density.
-/

public section

namespace SigmaModel
namespace JoinContNearLinear

/-- The chart takes values in the unit sphere off the common zero of its arguments. -/
theorem norm_chart (a : ℝ) (u : E2) (h : 0 < ‖u‖ ^ 2 + a ^ 2) : ‖joinChartProfile a u‖ = 1 := by
  have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hs : ‖joinChartProfile a u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [joinChartProfile, Fin.sum_univ_three, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    rw [hu] at h ⊢
    have h' := h.ne'
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div,
      div_eq_one_iff_eq (pow_ne_zero 2 h')]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hs, one_pow])

/-- At multiplier zero the chart is the north pole, away from the origin. -/
theorem chart_zero {u : E2} (hu : u ≠ 0) : joinChartProfile 0 u = joinNorth := by
  have h : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  ext i
  fin_cases i <;> simp [joinChartProfile, joinNorth, h]

/-- Joint smoothness of the chart in its argument and its multiplier. -/
theorem contDiffAt_chart {n : WithTop ℕ∞} {u : E2} {a : ℝ} (h : ‖u‖ ^ 2 + a ^ 2 ≠ 0) :
    ContDiffAt ℝ n (fun p : E2 × ℝ => joinChartProfile p.2 p.1) (u, a) := by
  have hc (i : Fin 2) : ContDiffAt ℝ n (fun p : E2 × ℝ => p.1 i) (u, a) :=
    contDiffAt_euclidean.1 (contDiffAt_fst (p := (u, a))) i
  have ha : ContDiffAt ℝ n (fun p : E2 × ℝ => p.2) (u, a) := contDiffAt_snd
  have hn : ContDiffAt ℝ n (fun p : E2 × ℝ => ‖p.1‖ ^ 2) (u, a) := contDiffAt_fst.norm_sq ℝ
  have hd := hn.add (ha.pow 2)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact ((contDiffAt_const.mul ha).mul (hc 0)).div hd h
  · exact ((contDiffAt_const.mul ha).mul (hc 1)).div hd h
  · exact (hn.sub (ha.pow 2)).div hd h

private theorem chart_eq_rational (a : ℝ) (u : E2) :
    joinChartProfile a u = InsertionEnergyAux.rational u a := by
  have h := congrFun (InsertionEnergyAux.profile_eq_rational (fun _ => a) 1 1
    (ContinuousLinearEquiv.refl ℝ E2)) u
  rw [one_mul, ContinuousLinearEquiv.refl_apply] at h
  rw [← h]
  change _ = joinChartProfile (1 * a) u
  rw [one_mul]

/-- The energy density of the chart composed with a differentiable argument and multiplier. -/
theorem density_chart {u : E2 → E2} {a : E2 → ℝ} {x : E2} {U : E2 →L[ℝ] E2}
    {b : E2 →L[ℝ] ℝ} (hu : HasFDerivAt u U x) (ha : HasFDerivAt a b x)
    (hd : ‖u x‖ ^ 2 + a x ^ 2 ≠ 0) :
    insertionEnergyDensity (fun z => joinChartProfile (a z) (u z)) x =
      (∑ i : Fin 2, 4 * ‖a x • U (EuclideanSpace.single i 1) -
        b (EuclideanSpace.single i 1) • u x‖ ^ 2 / (‖u x‖ ^ 2 + a x ^ 2) ^ 2) / 2 := by
  have hq : DifferentiableAt ℝ (fun z => InsertionEnergyAux.rational (u z) (a z)) x := by
    simp only [← chart_eq_rational]
    exact DifferentiableAt.comp (g := fun p : E2 × ℝ => joinChartProfile p.2 p.1)
      (f := fun z => (u z, a z)) x
      ((contDiffAt_chart (n := 1) hd).differentiableAt one_ne_zero)
      (hu.differentiableAt.prodMk ha.differentiableAt)
  simp only [insertionEnergyDensity, chart_eq_rational,
    InsertionEnergyAux.rational_metric hu ha hd hq]

end JoinContNearLinear
end SigmaModel
