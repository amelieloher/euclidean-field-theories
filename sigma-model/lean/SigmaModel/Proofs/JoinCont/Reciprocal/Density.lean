module

public import SigmaModel.Statements.JoinCont.LinearCut
public import SigmaModel.Proofs.Geom.Energy.Metric

/-! The energy-density bound for the reciprocal cutoff, P2:L4131–4144. -/

public section

open Filter Topology

namespace SigmaModel.JoinContReciprocalDensity

open InsertionEnergyAux (rational)

private theorem reciprocal_chart (w : Amb 3) (l : ℝ) (hw : ‖w‖ = 1)
    (h : 0 < 1 + w 2) :
    halfSpaceMobius 0 l w = -rational (-(l • joinReciprocal w)) 1 := by
  have hs : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have hs : ‖w‖ ^ 2 = 1 := by simp [hw]
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] using hs
  have hd : halfSpaceMobiusDenom 0 l w = 1 + w 2 + l ^ 2 * (1 - w 2) := by
    simp [halfSpaceMobiusDenom]
    ring
  have hn : ‖l • joinReciprocal w‖ ^ 2 = l ^ 2 * (1 - w 2) / (1 + w 2) := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, joinReciprocal,
      PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    field_simp [h.ne']
    linear_combination l ^ 2 * hs
  have he : ‖l • joinReciprocal w‖ ^ 2 + 1 =
      halfSpaceMobiusDenom 0 l w / (1 + w 2) := by
    rw [hn, hd]
    field_simp [h.ne']
    ring
  have hd₀ : halfSpaceMobiusDenom 0 l w ≠ 0 := by
    intro hz
    rw [hz, zero_div] at he
    linarith [sq_nonneg ‖l • joinReciprocal w‖]
  have hprofile (v : E2) :
      rational v 1 = insertionProfile (fun _ => 1) 1 1 (ContinuousLinearEquiv.refl ℝ E2) v := by
    simpa using (congrFun (InsertionEnergyAux.profile_eq_rational
      (fun _ => 1) 1 1 (ContinuousLinearEquiv.refl ℝ E2)) v).symm
  rw [hprofile]
  ext i
  fin_cases i <;> simp [halfSpaceMobius, insertionProfile] <;> rw [he]
  all_goals try rw [hn]
  all_goals try simp [joinReciprocal]
  all_goals field_simp [h.ne', hd₀]
  all_goals rw [hd]
  all_goals ring

private theorem differentiableAt_reciprocal {q : JoinContField} {x : E2}
    (hq : DifferentiableAt ℝ q x) (h : 0 < 1 + q x 2) :
    DifferentiableAt ℝ (fun z => joinReciprocal (q z)) x := by
  have hc (i : Fin 3) : DifferentiableAt ℝ (fun z => q z i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hq
  have hs : DifferentiableAt ℝ (fun z => 1 + q z 2) x :=
    (differentiableAt_const (c := (1 : ℝ))).add (hc 2)
  let v : E2 → Fin 2 → ℝ := fun z => ![q z 0, -q z 1]
  have hv : DifferentiableAt ℝ v x := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact hc 0
    · exact (hc 1).neg
  let toPlane := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  exact (hs.inv h.ne').smul (toPlane.differentiableAt.comp x hv)

private theorem chart_direction_bound {u : E2 → E2} {x : E2}
    (hu : DifferentiableAt ℝ u x) (v : E2) :
    ‖fderiv ℝ (fun z => -rational (u z) 1) x v‖ ^ 2 ≤ 4 * ‖fderiv ℝ u x v‖ ^ 2 := by
  have hd (y : E2) : ‖y‖ ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by positivity
  have hs : Differentiable ℝ (fun y : E2 => rational y 1) :=
    (InsertionEnergyAux.rational_smooth (n := 1) contDiff_id contDiff_const hd).differentiable
      (by simp)
  have hm := InsertionEnergyAux.rational_metric hu.hasFDerivAt
    (hasFDerivAt_const (c := (1 : ℝ)) x) (hd (u x)) (hs.differentiableAt.comp x hu) v
  change ‖fderiv ℝ (-(fun z => rational (u z) 1)) x v‖ ^ 2 ≤ _
  rw [fderiv_neg, neg_apply, norm_neg, hm]
  simp only [one_smul, zero_apply, zero_smul, sub_zero, one_pow]
  apply div_le_self (by positivity)
  nlinarith [sq_nonneg ‖u x‖, sq_nonneg (‖u x‖ ^ 2)]

end SigmaModel.JoinContReciprocalDensity

namespace SigmaModel

open JoinContReciprocalDensity InsertionEnergyAux in
/-- The reciprocal-coordinate derivative controls the energy density of the cut map. -/
theorem JoinContReciprocalDensity.proof : JoinContReciprocalDensity.Stmt := by
  intro q l x hq hl hunit h
  let g := fun z => l z • joinReciprocal (q z)
  let u := -g
  have hg : DifferentiableAt ℝ g x := hl.smul (differentiableAt_reciprocal hq h)
  have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp x hq
  have hden : ContinuousAt (fun z => 1 + q z 2) x := continuousAt_const.add hcoord.continuousAt
  have he : (fun z => halfSpaceMobius 0 (l z) (q z)) =ᶠ[nhds x]
      (fun z => -rational (u z) 1) := by
    filter_upwards [hunit, continuousAt_const.eventually_lt hden h] with z hz hd
    exact reciprocal_chart (q z) (l z) hz hd
  have hb (i : Fin 2) :
      ‖fderiv ℝ (fun z => halfSpaceMobius 0 (l z) (q z)) x (EuclideanSpace.single i 1)‖ ^ 2 ≤
        4 * ‖fderiv ℝ g x‖ ^ 2 := by
    rw [he.fderiv_eq]
    refine (chart_direction_bound hg.neg (EuclideanSpace.single i 1)).trans ?_
    change 4 * ‖fderiv ℝ (-g) x (EuclideanSpace.single i 1)‖ ^ 2 ≤ 4 * ‖fderiv ℝ g x‖ ^ 2
    rw [fderiv_neg, neg_apply, norm_neg]
    have hop := (fderiv ℝ g x).le_opNorm (EuclideanSpace.single i 1)
    have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
      (PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) i 1).trans norm_one
    rw [hsingle, mul_one] at hop
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop 2) (by norm_num)
  unfold insertionEnergyDensity
  rw [Fin.sum_univ_two]
  change (_ + _) / 2 ≤ 4 * ‖fderiv ℝ g x‖ ^ 2
  linarith [hb 0, hb 1]

end SigmaModel
