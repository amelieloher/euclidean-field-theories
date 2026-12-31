module

public import SigmaModel.Defs.Pred.Matrix
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Pred.ShortestLift.Bounds

/-!
# Periodization estimates for IncrementHessian
Uniform entry and periodization error bounds for P2:L2891–2893.
-/

public section

namespace SigmaModel.IncrementHessian

open SigmaModel.Pred Bg.PathGeometry

noncomputable section

/-- The absolute sum of a graph exponential on the plane. -/
def periodizationMass (a : ℝ) : ℝ := ∑' z : Lattice, Real.exp (-a * stepNorm z)

theorem periodizationMass_nonneg (a : ℝ) : 0 ≤ periodizationMass a :=
  tsum_nonneg fun _ => Real.exp_nonneg _

private theorem fibre_bound {R : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (q : Site R R) (f : {z : Lattice // (Periods.square R R).proj z = q} → ℝ) (d : ℕ)
    (hf : ∀ z, |f z| ≤ B * Real.exp (-2 * a * stepNorm z.val))
    (hd : ∀ z, f z ≠ 0 → d ≤ stepNorm z.val) :
    |∑' z, f z| ≤ B * periodizationMass a * Real.exp (-a * d) := by
  let p (z : Lattice) := (B * Real.exp (-a * d)) * Real.exp (-a * stepNorm z)
  have hp : Summable p := (ShortestLift.summable_stepNorm_exp ha).mul_left _
  have hp0 (z : Lattice) : 0 ≤ p z := by dsimp [p]; positivity
  have hle (z : {z : Lattice // (Periods.square R R).proj z = q}) : |f z| ≤ p z := by
    by_cases hz : f z = 0
    · simpa [hz] using hp0 z
    refine (hf z).trans ?_
    dsimp only [p]
    rw [mul_assoc B, ← Real.exp_add]
    gcongr
    have hzr : (d : ℝ) ≤ stepNorm z.val := by exact_mod_cast hd z hz
    nlinarith only [mul_le_mul_of_nonneg_left hzr ha.le]
  have hs := (hp.subtype (fun z => (Periods.square R R).proj z = q)).of_nonneg_of_le
    (fun z => abs_nonneg (f z)) hle
  calc
    |∑' z, f z| ≤ ∑' z, |f z| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hs)
    _ ≤ ∑' z : {z : Lattice // (Periods.square R R).proj z = q}, p z :=
      hs.tsum_le_tsum hle (hp.subtype _)
    _ ≤ ∑' z, p z := hp.tsum_subtype_le p _ hp0
    _ = _ := by rw [tsum_mul_left, periodizationMass]; ring

/-- Periodizing an exponentially bounded convolution retains entry decay uniformly in the side. -/
theorem folded_entry {R : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {κ : Lattice → ℝ} (hκ : ∀ z, |κ z| ≤ B * Real.exp (-2 * a * stepNorm z))
    (x y : Site R R) :
    |planeFold R (convKer κ) x y| ≤ B * periodizationMass a * Real.exp (-a * siteDist x y) := by
  rw [planeFold, LiftChartBounds.fold_conv_displacement]
  apply fibre_bound ha hB _ _ _ (fun z => hκ z.val)
  intro z _
  exact dist_le_of_reduce x y z.val z.property

private theorem period_norm {R : ℕ} (z : Lattice)
    (hz : (Periods.square R R).proj z = 0) (hne : z ≠ 0) : R ≤ stepNorm z := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  have hcast (j : Fin 2) : (z j : ZMod R) = 0 := by
    fin_cases j
    · exact congrArg Prod.fst hz
    · exact congrArg Prod.snd hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (z j) R).mp (hcast j)
  have hdiv' : R ∣ (z j).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr hj) hdiv').trans ?_
  fin_cases j <;> simp [stepNorm]

/-- Once a representative is singled out, all other windings have length at
least the side minus the length of that representative. -/
theorem folded_winding_error {R : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {κ : Lattice → ℝ} (hκ : ∀ z, |κ z| ≤ B * Real.exp (-2 * a * stepNorm z))
    (x y : Site R R) (z : Lattice) (hz : (Periods.square R R).proj z = y - x) :
    |planeFold R (convKer κ) x y - κ z| ≤
      B * periodizationMass a * Real.exp (-a * (R - stepNorm z : ℕ)) := by
  classical
  rw [planeFold, LiftChartBounds.fold_conv_displacement]
  let I := {w : Lattice // (Periods.square R R).proj w = y - x}
  let z₀ : I := ⟨z, hz⟩
  have hs : Summable (fun w : I => κ w.val) :=
    ((ShortestLift.summable_stepNorm_exp (show 0 < 2 * a by positivity)).mul_left B
      |>.subtype _).of_norm_bounded (fun w => by
        simpa only [Real.norm_eq_abs, Function.comp_apply, neg_mul] using hκ w.val)
  rw [hs.tsum_eq_add_tsum_ite z₀]
  change |κ z + (∑' w : I, if w = z₀ then 0 else κ w.val) - κ z| ≤ _
  rw [add_sub_cancel_left]
  apply fibre_bound ha hB _ _ _
  · intro w
    split_ifs
    · simp; positivity
    · exact hκ w.val
  · intro w hw
    have hne : w.val ≠ z := by
      intro he
      exact hw (ite_eq_left (Subtype.ext he))
    have hdiff : (Periods.square R R).proj (w.val - z) = 0 := by
      rw [map_sub, w.property, hz, sub_self]
    have hn := period_norm (w.val - z) hdiff (sub_ne_zero.mpr hne)
    have htri := ObsLoads.stepNorm_add_le w.val (-z)
    rw [ObsLoads.stepNorm_neg, ← sub_eq_add_neg] at htri
    omega

end

end SigmaModel.IncrementHessian
