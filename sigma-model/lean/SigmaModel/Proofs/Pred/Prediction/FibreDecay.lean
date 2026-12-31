module

public import SigmaModel.Proofs.Pred.Prediction.RowProduct
import SigmaModel.Proofs.Spin.Covariance.PeriodGeometry
import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-! Uniform exponential sums over square-period fibres, at P2:L2433 and L3276–3279. -/

public section

namespace SigmaModel.Pred.Prediction

open SpinCovarianceProof

private theorem fiber_equiv {R : ℕ} [NeZero R] (x : Lattice) (Y : Site R R) :
    ∃ e : Lattice ≃ {y : Lattice // (Periods.square R R).proj y = Y},
      ∀ a, (e a).val =
        x + (Periods.square R R).lift (Y - (Periods.square R R).proj x) +
          rectangleShift R R a := by
  let T := Periods.square R R
  let v := x + T.lift (Y - T.proj x)
  have hv : T.proj v = Y := by simp [v,T.proj_lift]
  let f (a : Lattice) : {y : Lattice // T.proj y = Y} := ⟨v + rectangleShift R R a, by
    rw [map_add,hv,(rectangleShift_range R R _).mpr ⟨a,rfl⟩,add_zero]⟩
  have hi : Function.Injective f := fun a b h =>
    rectangleShift_injective R R (add_left_cancel (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a,ha⟩ := (rectangleShift_range R R (y.val-v)).mp (by
      rw [map_sub,y.property,hv,sub_self])
    exact ⟨a,Subtype.ext (by dsimp [f]; rw [ha,add_sub_cancel])⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl⟩

private theorem centered_norm {R : ℕ} [NeZero R] (u : Site R R) (a : Lattice) :
    (R : ℝ) * stepNorm a / 2 ≤
      (stepNorm ((Periods.square R R).lift u + rectangleShift R R a) : ℝ) := by
  have h (z : ZMod R) (n : ℤ) :
      (R : ℝ) * |(n : ℝ)| / 2 ≤ |(z.valMinAbs : ℝ) + (R : ℝ)*n| := by
    by_cases hn : n = 0
    · simp [hn]
    · have h₁ : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : 1 ≤ n.natAbs := by omega
        have h : (1 : ℤ) ≤ |n| := by rw [← Int.natCast_natAbs]; exact_mod_cast this
        exact_mod_cast h
      have hz : 2 * |(z.valMinAbs : ℝ)| ≤ R := by
        have hh := ZMod.natAbs_valMinAbs_le z
        have : 2 * z.valMinAbs.natAbs ≤ R := by omega
        have h : (2 : ℤ) * |z.valMinAbs| ≤ R := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast this
        exact_mod_cast h
      have hh := abs_sub_abs_le_abs_sub ((R : ℝ)*n) (-(z.valMinAbs : ℝ))
      rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ R),abs_neg,sub_neg_eq_add,
        add_comm] at hh
      nlinarith only [hh,hz,mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ R by positivity)]
  have h₀ := h u.1 (a 0)
  have h₁ := h u.2 (a 1)
  simp only [stepNorm,Nat.cast_add,Periods.square,
    rectangleShift,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  have hn (t : ℤ) : (t.natAbs : ℝ) = |(t : ℝ)| := by
    rw [← Int.cast_abs]
    simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs t)
  simp only [hn,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linarith

/-- Uniform fibre mass at rate reduced by a factor two, when the period is at least the scale. -/
theorem fiber_exp_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (s : ℝ), 0 < s → s ≤ R →
      ∀ x : Lattice, ∀ Y : Site R R,
        Summable (fun y : {y // (Periods.square R R).proj y = Y} =>
          Real.exp (-a * stepNorm (x-y.val)/s)) ∧
        (∑' y : {y // (Periods.square R R).proj y = Y},
          Real.exp (-a * stepNorm (x-y.val)/s)) ≤
          C * Real.exp (-(a/2) * siteDist ((Periods.square R R).proj x) Y/s) := by
  let m (a' : Lattice) := Real.exp (-(a/4)*stepNorm a')
  have hm := step_exp_summable (by positivity : 0 < a/4)
  let C := ∑' z, m z
  have hC : 0 < C := hm.tsum_pos (fun _ => Real.exp_nonneg _) 0 (Real.exp_pos _)
  refine ⟨C,hC,fun R _ s hs hsR x Y => ?_⟩
  let T := Periods.square R R
  obtain ⟨e,he⟩ := fiber_equiv x Y
  let f (y : {y // T.proj y = Y}) := Real.exp (-a * stepNorm (x-y.val)/s)
  let d := siteDist (T.proj x) Y
  have hb (z : Lattice) : f (e z) ≤ Real.exp (-(a/2)*d/s) * m z := by
    have hdiff : x - (e z).val =
        - (T.lift (Y - T.proj x) + rectangleShift R R z) := by rw [he]; abel
    have hnorm := centered_norm (Y - T.proj x) z
    have hd : d ≤ stepNorm (T.lift (Y - T.proj x) + rectangleShift R R z) := by
      dsimp [d]
      rw [← SquareTorus.graphDist_eq]
      apply ObsLoads.graphDist_le
      rw [map_add,T.proj_lift,(rectangleShift_range R R _).mpr ⟨z,rfl⟩,add_zero]
    dsimp [f,m]
    rw [hdiff,ObsLoads.stepNorm_neg,← Real.exp_add,Real.exp_le_exp]
    have hd' : (d : ℝ) ≤ stepNorm (T.lift (Y - T.proj x)+rectangleShift R R z) :=
      by exact_mod_cast hd
    have hr : s * stepNorm z / 2 ≤ (R : ℝ)*stepNorm z / 2 := by gcongr
    -- Both the quotient distance and half the period displacement bound the length.
    apply (le_of_mul_le_mul_right ?_ hs)
    field_simp
    nlinarith only [hd',hr.trans hnorm]
  have hsum : Summable (f ∘ e) := (hm.mul_left (Real.exp (-(a/2)*d/s))).of_nonneg_of_le
    (fun _ => Real.exp_nonneg _) hb
  refine ⟨e.summable_iff.mp hsum,?_⟩
  rw [← e.tsum_eq f]
  calc
    _ ≤ ∑' z, Real.exp (-(a/2)*d/s) * m z :=
      hsum.tsum_le_tsum hb (hm.mul_left _)
    _ = _ := by rw [tsum_mul_left]; exact mul_comm _ _

end SigmaModel.Pred.Prediction


