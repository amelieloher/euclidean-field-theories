module

public import SigmaModel.Proofs.Replace.Compare.Geometry
public import SigmaModel.Proofs.Replace.Compare.Routing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting Poincaré inequality for the comparison test (P2:L1315). -/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry SigmaModel.CostTuples

namespace SigmaModel.Replace.Compare

noncomputable section

variable {R : ℕ} [NeZero R]

/-- A horizontal shift by the diameter of a square sends all of its sites outside it. -/
theorem ball_shift_outside {r : ℕ} (hR : 8*r+4 ≤ R) (o x : Site R R)
    (hx : x ∈ ball o r) :
    x + (((2*r+1 : ℕ) : ZMod R), (0:ZMod R)) ∉ ball o r := by
  intro hy
  have h₁ := (ball_coord hx).1
  have h₂ := (ball_coord hy).1
  have hshift : (x + (((2*r+1 : ℕ) : ZMod R), (0:ZMod R))).1 - o.1 -
      (x.1-o.1) = ((2*r+1 : ℕ) : ZMod R) := by
    simp only [Prod.fst_add]
    abel
  have hval : (((2*r+1 : ℕ) : ZMod R)).valMinAbs = (2*r+1 : ℕ) := by
    rw [← Int.cast_natCast]
    exact centered_cast _ (Or.inr ⟨by omega, by omega⟩)
  have hdist := ZMod.natAbs_valMinAbs_add_le
    ((x + (((2*r+1 : ℕ) : ZMod R), (0:ZMod R))).1-o.1) (-(x.1-o.1))
  rw [← sub_eq_add_neg, hshift, hval] at hdist
  have hadd := Int.natAbs_add_le
    ((x + (((2*r+1 : ℕ) : ZMod R), (0:ZMod R))).1-o.1).valMinAbs
    (-(x.1-o.1)).valMinAbs
  rw [ZMod.natAbs_valMinAbs_neg] at hadd
  omega

/-- The counting L¹ norm of a vector field vanishing outside the square. -/
theorem square_poincare {r : ℕ} (hR : 8*r+4 ≤ R) (o : Site R R)
    (z : Site R R → Amb 3) (hz : ∀ x ∉ ball o r, z x = 0) {j : ℝ} (hj : 1 ≤ j) :
    ∑ x, ‖z x‖ ≤ (2*r+1 : ℝ) ^ (3-2/j) * (∑ e : Bond R, ‖diff z e‖^j)^(1/j) := by
  classical
  let A := ball o r
  let N := 2*r+1
  let d : Site R R := ((N : ℕ),0)
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hd : siteDist 0 d = N := by
    have hval : (d.1).valMinAbs = (N : ℤ) := by
      change ((N : ℕ) : ZMod R).valMinAbs = (N : ℤ)
      rw [← Int.cast_natCast]
      exact centered_cast _ (Or.inr ⟨by dsimp [N]; omega, by dsimp [N]; omega⟩)
    rw [dist_centered]
    simp only [sub_zero, centeredSite, Matrix.cons_val_zero, Matrix.cons_val_one,
      hval, show d.2 = 0 from rfl, ZMod.valMinAbs_zero, Int.natAbs_zero,
      Int.natAbs_natCast, add_zero]
  have hcard : A.card = N^2 := CostTuples.square_card _ (by omega)
  have hzshift (x : Site R R) (hx : x ∈ A) : z (x+d) = 0 :=
    hz _ (ball_shift_outside hR o x hx)
  have hsum : ∑ x ∈ A, ‖z x‖^j ≤ (N : ℝ)^j * ∑ e : Bond R, ‖diff z e‖^j := by
    calc
      _ = ∑ x ∈ A, ‖z (x+d)-z x‖^j := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [hzshift x hx]
      _ ≤ ∑ x, ‖z (x+d)-z x‖^j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by simpa [hd] using sum_shift_rpow_le z d hj
  have hs : ∑ x, ‖z x‖ = ∑ x ∈ A, ‖z x‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp [hz x hx]
  rw [hs]
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg A hj (fun _ => 1) (fun x => ‖z x‖)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_pow] at hH
  apply hH.trans
  have hpow := Real.rpow_le_rpow (show 0 ≤ ∑ x ∈ A, ‖z x‖^j by positivity) hsum
    (show 0 ≤ j⁻¹ by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) (by positivity), ← Real.rpow_mul hN.le,
    mul_inv_cancel₀ (by linarith : j ≠ 0), Real.rpow_one] at hpow
  calc
    _ ≤ ((N:ℝ)^2)^(1-j⁻¹) * ((N:ℝ) * (∑ e : Bond R, ‖diff z e‖^j)^j⁻¹) := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      rw [← mul_assoc, ← Real.rpow_add_one hN.ne']
      push_cast
      rw [show 2*(1-j⁻¹)+1 = 3-2/j by ring, one_div]
      have hN' : (N:ℝ) = 2*r+1 := by dsimp [N]; push_cast; ring
      rw [hN']

end
end SigmaModel.Replace.Compare

