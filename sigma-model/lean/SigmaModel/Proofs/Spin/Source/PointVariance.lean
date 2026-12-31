module

public import SigmaModel.Proofs.Spin.Source.AuxVariance

/-!
# The corrected planar variance factor
L3494 and L3498. The auxiliary row variance differs from the
actual planar variance by the exponential row-tail estimate.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus SpinContraction

/-- Absolute value of a finite scalar covariance form with a row mass bound. -/
theorem finite_variance_bound {X : Type} [Fintype X] (p : X → ℝ) (C : X → X → ℝ)
    (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hp : ∑ x, |p x| ≤ K)
    (hC : ∀ x y, |C x y| ≤ B) :
    |∑ x, ∑ y, p x * C x y * p y| ≤ B * K ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have H (x : X) : |∑ y, p x * C x y * p y| ≤ |p x| * B * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    calc
      _ ≤ ∑ y, |p x| * B * |p y| := by
        apply Finset.sum_le_sum
        intro y _
        gcongr
        exact hC x y
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  calc
    _ ≤ ∑ x, |p x| * B * K := Finset.sum_le_sum fun x _ => H x
    _ = (∑ x, |p x|) * B * K := by rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ K * B * K := by gcongr
    _ = _ := by ring

/-- The planar quadratic form has a uniform bound from the row and kernel masses. -/
theorem planar_variance_bound (c C B : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (o : Lattice) (p : Lattice → ℝ) (hp : StarLe c o p C) (K : Lattice → Lattice → ℝ)
    (hK : ∀ x y, |K x y| ≤ B) :
    |∑' x, ∑' y, p x * K x y * p y| ≤ B * C ^ 2 := by
  obtain ⟨hps, hpB⟩ := star_abs_mass hc o p hp
  have hs (x : Lattice) : Summable (fun y => |p x * K x y * p y|) :=
    (hps.mul_left (|p x| * B)).of_nonneg_of_le (fun y => abs_nonneg _) fun y => by
      simp only [abs_mul]
      gcongr
      exact hK x y
  have H (x : Lattice) : |∑' y, p x * K x y * p y| ≤ |p x| * B * C := by
    have h0 : |∑' y, p x * K x y * p y| ≤ ∑' y, |p x * K x y * p y| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs x :
          Summable (fun y => ‖p x * K x y * p y‖))
    refine h0.trans ?_
    calc
      _ ≤ ∑' y, |p x| * B * |p y| :=
        (hs x).tsum_le_tsum (fun y => by simp only [abs_mul]; gcongr; exact hK x y)
          (hps.mul_left _)
      _ ≤ _ := by rw [tsum_mul_left]; gcongr
  have hsp : Summable (fun x => |∑' y, p x * K x y * p y|) := by
    exact ((hps.mul_right B).mul_right C).of_nonneg_of_le (fun x => abs_nonneg _) H
  calc
    _ ≤ ∑' x, |∑' y, p x * K x y * p y| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (by simpa only [Real.norm_eq_abs] using hsp :
          Summable (fun x => ‖∑' y, p x * K x y * p y‖))
    _ ≤ ∑' x, |p x| * B * C := hsp.tsum_le_tsum H ((hps.mul_right B).mul_right C)
    _ = (∑' x, |p x|) * B * C := by rw [tsum_mul_right, tsum_mul_right]
    _ ≤ C * B * C := by gcongr
    _ = _ := by ring

end SigmaModel.SpinSource
