module

public import SigmaModel.Proofs.Pred.Distance.PeriodFibres

/-! CutPeriodImages, P2:L2891. -/

public section

namespace SigmaModel.Pred.Distance

private theorem image_coord {R : ℕ} {u m : ℤ} (hu : 2 * |u| ≤ (R : ℤ)) :
    (R : ℝ) / 2 * (m.natAbs : ℝ) ≤ ((u - (R : ℤ) * m).natAbs : ℝ) := by
  by_cases hm : m = 0
  · simp [hm]
  have hmu : (1 : ℝ) ≤ (m.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hm
  have h := abs_sub_abs_le_abs_sub ((R : ℤ) * m) u
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg R), abs_sub_comm] at h
  have h' := (Int.cast_le (R := ℝ)).2 h
  have hu' := (Int.cast_le (R := ℝ)).2 hu
  push_cast at h' hu'
  simp only [Nat.cast_natAbs, Int.cast_abs] at hmu ⊢
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (sub_nonneg.mpr hmu)]

private theorem image_steps {R : ℕ} (x y m : Lattice)
    (h : ∀ j, 2 * |x j - y j| ≤ (R : ℤ)) :
    (R : ℝ) / 2 * stepNorm m ≤ stepNorm (x - (y + R • m)) := by
  have h₀ := image_coord (m := m 0) (h 0)
  have h₁ := image_coord (m := m 1) (h 1)
  simp only [stepNorm, Nat.cast_add, Pi.sub_apply, Pi.add_apply] at *
  change (R : ℝ) / 2 * ((m 0).natAbs + ((m 1).natAbs : ℝ)) ≤
    ((x 0-(y 0+(R : ℤ)*m 0)).natAbs : ℝ) + ((x 1-(y 1+(R : ℤ)*m 1)).natAbs : ℝ)
  rw [show x 0 - (y 0 + (R : ℤ) * m 0) = x 0 - y 0 - R * m 0 by ring,
    show x 1 - (y 1 + (R : ℤ) * m 1) = x 1 - y 1 - R * m 1 by ring]
  linarith

private theorem image_bound {R : ℕ} (hR : 3 ≤ R) {a : ℝ} (ha : 0 < a)
    (x y m : Lattice) (h : ∀ j, 2 * |x j - y j| ≤ (R : ℤ)) (hm : m ≠ 0) :
    Real.exp (-a * stepNorm (x - (y + R • m))) ≤
      Real.exp (-a * R / 2) * (Real.exp (3 * a / 2) *
        Real.exp (-(3 * a / 2) * stepNorm m)) := by
  have hn : (1 : ℝ) ≤ stepNorm m := by
    have hh : stepNorm m ≠ 0 := by
      intro hz
      apply hm
      funext j
      simp only [stepNorm] at hz
      fin_cases j <;> simp_all
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
  have hR' : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hd := image_steps x y m h
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hR') (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_left hd ha.le,
    mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr hR') (sub_nonneg.mpr hn))]

end SigmaModel.Pred.Distance

namespace SigmaModel

open SigmaModel.Pred SigmaModel.Pred.Distance

theorem CutPeriodImages.proof : CutPeriodImages.Stmt := by
  intro a ha
  let S := ∑' m : Lattice, Real.exp (-(3 * a / 2) * stepNorm m)
  have hs := exp_steps_summable (show 0 < 3 * a / 2 by positivity)
  have hS : 0 < S := (Real.exp_pos _).trans_le (hs.le_tsum 0 (fun _ _ => Real.exp_nonneg _))
  refine ⟨Real.exp (3 * a / 2) * S, by positivity, ?_⟩
  intro R _ hR B K hB hK hp x y hxy
  rw [planeFold_images K hp]
  let f (m : Lattice) := if m = 0 then 0 else K x (y + R • m)
  let c := B * Real.exp (-a * R / 2) * Real.exp (3 * a / 2)
  have hf (m : Lattice) : |f m| ≤ c * Real.exp (-(3 * a / 2) * stepNorm m) := by
    by_cases hm : m = 0
    · simp only [f, hm, ite_true, abs_zero]
      unfold c
      positivity
    · simp only [f, hm, ite_false]
      exact (hK _ _).trans (by
        calc
          _ ≤ B * _ := mul_le_mul_of_nonneg_left (image_bound hR ha x y m hxy hm) hB
          _ = _ := by unfold c; ring)
  have hfs : Summable (fun m => |f m|) :=
    (hs.mul_left c).of_nonneg_of_le (fun _ => abs_nonneg _) hf
  have he (m : Lattice) : K x (y + R • m) = f m + if m = 0 then K x y else 0 := by
    by_cases hm : m = 0 <;> simp [f, hm]
  simp_rw [he]
  have hi := hasSum_ite_eq (0 : Lattice) (K x y)
  rw [hfs.of_abs.tsum_add hi.summable, hi.tsum_eq, add_sub_cancel_right]
  calc
    |∑' m, f m| ≤ ∑' m, |f m| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f)
        (by simpa only [Real.norm_eq_abs] using hfs)
    _ ≤ ∑' m, c * Real.exp (-(3 * a / 2) * stepNorm m) :=
      hfs.tsum_le_tsum hf (hs.mul_left c)
    _ = _ := by rw [tsum_mul_left]; unfold c S; ring

end SigmaModel
