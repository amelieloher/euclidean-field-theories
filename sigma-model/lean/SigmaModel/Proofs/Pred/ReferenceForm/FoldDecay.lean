module

public import SigmaModel.Proofs.Pred.ReferenceForm.SquarePeriods
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Square periodisation preserves the reference entry rate, P2:L2384–2404. -/

public section

open SigmaModel.Pred

namespace SigmaModel.PredReference

private theorem centered_abs {R : ℕ} [NeZero R] (z : ZMod R) :
    2 * |(z.valMinAbs : ℝ)| ≤ R := by
  have h := ZMod.natAbs_valMinAbs_le z
  have hz : 2 * z.valMinAbs.natAbs ≤ R := by omega
  have hreal : (2 : ℝ) * (z.valMinAbs.natAbs : ℝ) ≤ R := by exact_mod_cast hz
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hreal

private theorem coordinate_image_bound {R : ℕ} [NeZero R] (v a : ℤ)
    (hv : 2 * |(v : ℝ)| ≤ R) :
    |(v : ℝ)| + |(a : ℝ)| - 1 ≤ |(R : ℝ) * (a : ℝ) + (v : ℝ)| := by
  by_cases ha : a = 0
  · simp [ha]
  · have hR : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne R)
    have hA : 1 ≤ |(a : ℝ)| := by
      have hnat : 1 ≤ a.natAbs := by omega
      have hreal : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hreal
    have H := abs_sub_abs_le_abs_sub ((R : ℝ) * (a : ℝ)) (-(v : ℝ))
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (R : ℝ))] at H
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hA)]

private theorem image_length {R : ℕ} [NeZero R] (x y : Site R R) (a : ℤ × ℤ) :
    (siteDist x y : ℝ) + euclNorm ![a.1, a.2] - 2 ≤
      (stepNorm (squarePeriodMap R a + (Periods.square R R).lift (y - x)) : ℝ) := by
  have h₁ := coordinate_image_bound (R := R) (y.1 - x.1).valMinAbs a.1
    (centered_abs (y.1 - x.1))
  have h₂ := coordinate_image_bound (R := R) (y.2 - x.2).valMinAbs a.2
    (centered_abs (y.2 - x.2))
  have he := ObsLoads.euclNorm_le_stepNorm ![a.1, a.2]
  rw [SquareTorus.siteDist_comm x y]
  simp only [stepNorm, siteDist, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    squarePeriodMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    Periods.square, Prod.snd_sub, Prod.fst_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at *
  linarith

/-- The full entry decay rate survives summation over a square period fibre. -/
theorem fold_entry_decay {rate : ℝ} (hr : 0 < rate) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ} [NeZero R] {B : ℝ} (_hB : 0 ≤ B)
      {κ : Lattice → ℝ},
      (∀ z, |κ z| ≤ B * Real.exp (-rate * stepNorm z)) →
      ∀ x y : Site R R,
        |planeFold R (convKer κ) x y| ≤ C * B * Real.exp (-rate * siteDist x y) := by
  let m (a : ℤ × ℤ) := Real.exp (-rate * euclNorm ![a.1, a.2])
  have hm : Summable m := by
    apply (DriftMapRegularity.summable_exp_lattice hr).comp_injective
    intro a b h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  let C := Real.exp (2 * rate) * (1 + ∑' a, m a)
  have hmass : 0 ≤ ∑' a, m a := tsum_nonneg fun _ => Real.exp_nonneg _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R _ B hB κ hk x y
  have H (a : ℤ × ℤ) :
      |κ (squarePeriodMap R a + (Periods.square R R).lift (y-x))| ≤
        (Real.exp (2 * rate) * B * Real.exp (-rate * siteDist x y)) * m a := by
    refine (hk _).trans ?_
    dsimp only [m]
    rw [mul_comm (Real.exp (2 * rate)) B, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
    have he := mul_le_mul_of_nonneg_left (image_length x y a) hr.le
    linarith
  have hsum := (hm.mul_left (Real.exp (2 * rate) * B *
    Real.exp (-rate * siteDist x y))).of_nonneg_of_le (fun _ => abs_nonneg _) H
  rw [planeFold, LiftChartBounds.fold_conv_displacement, ← (squareFiber R (y-x)).tsum_eq]
  simp_rw [squareFiber_val]
  calc
    _ ≤ ∑' a : ℤ × ℤ, |κ (squarePeriodMap R a + (Periods.square R R).lift (y-x))| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm
          (f := fun a : ℤ × ℤ => κ (squarePeriodMap R a + (Periods.square R R).lift (y-x)))
          (by simpa only [Real.norm_eq_abs] using hsum)
    _ ≤ ∑' a, (Real.exp (2 * rate) * B * Real.exp (-rate * siteDist x y)) * m a :=
      hsum.tsum_le_tsum H (hm.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      dsimp only [C]
      have hp : 0 ≤ Real.exp (2 * rate) * B * Real.exp (-rate * siteDist x y) := by
        positivity
      nlinarith

end SigmaModel.PredReference
