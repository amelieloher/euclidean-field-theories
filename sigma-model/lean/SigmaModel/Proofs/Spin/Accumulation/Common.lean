module

public import SigmaModel.Proofs.Spin.Accumulation.Array
public import SigmaModel.Proofs.Spin.SameAncestor.LinearMoments
public import SigmaModel.Proofs.Spin.Covariance.FoldedLeading

/-! The common-ancestor quadratic cancellation, L3774–L3779. -/

public section

namespace SigmaModel.SpinAccumulation

open SpinCovarianceProof MeasureTheory

noncomputable section

/-- A row quadratic form with a bounded covariance kernel. -/
@[expose] def rowBilin {I : Type} [Fintype I] (C : I → I → ℝ) (p q : I → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * C x y * q y

theorem rowBilin_bound {I : Type} [Fintype I] (C : I → I → ℝ) (p q : I → ℝ)
    (K : ℝ) (hC : ∀ x y, |C x y| ≤ K) :
    |rowBilin C p q| ≤ K * (∑ x, |p x|) * ∑ y, |q y| := by
  unfold rowBilin
  calc
    _ ≤ ∑ x, ∑ y, |p x| * K * |q y| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC x y) (abs_nonneg _))
        (abs_nonneg _)
    _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul]; ring

theorem rowBilin_add {I : Type} [Fintype I] (C : I → I → ℝ) (p q r s : I → ℝ) :
    rowBilin C (p+q) (r+s) = rowBilin C p r + rowBilin C p s +
      rowBilin C q r + rowBilin C q s := by
  simp only [rowBilin, Pi.add_apply, add_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem rowBilin_scale {I : Type} [Fintype I] (C : I → I → ℝ) (p q : I → ℝ)
    (a b : ℝ) :
    rowBilin C (a • p) (b • q) = a*b*rowBilin C p q := by
  unfold rowBilin
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The double sum equals the quadratic form of the combined row. -/
theorem quadratic_combined {I : Type} [Fintype I] (u : Lattice →₀ ℝ)
    (C : I → I → ℝ) (p : Lattice → I → ℝ) (w : Lattice → ℝ) :
    spinQuadratic (fun x y => w x*w y*rowBilin C (p x) (p y)) u =
      rowBilin C (fun v => ∑ x ∈ u.support, (u x*w x)*p x v)
        (fun v => ∑ x ∈ u.support, (u x*w x)*p x v) := by
  let H (x y : Lattice) (v z : I) := u x*u y*(w x*w y*(p x v*C v z*p y z))
  simp only [spinQuadratic,Finsupp.sum,rowBilin,Finset.mul_sum,Finset.sum_mul]
  change (∑ x ∈ u.support, ∑ y ∈ u.support, ∑ v, ∑ z, H x y v z) = _
  calc
    _ = ∑ x ∈ u.support, ∑ v, ∑ y ∈ u.support, ∑ z, H x y v z :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ v, ∑ x ∈ u.support, ∑ y ∈ u.support, ∑ z, H x y v z := Finset.sum_comm
    _ = ∑ v, ∑ y ∈ u.support, ∑ x ∈ u.support, ∑ z, H x y v z :=
      Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ v, ∑ y ∈ u.support, ∑ z, ∑ x ∈ u.support, H x y v z :=
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ v, ∑ z, ∑ y ∈ u.support, ∑ x ∈ u.support, H x y v z :=
      Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_congr rfl fun x _ => by dsimp [H]; ring

/-- A zero-mass combination of rows after coalescence, and its weighted
correction, have the two separate absolute mass bounds. -/
theorem combined_row_mass {I : Type} [Fintype I] (u : Lattice →₀ ℝ)
    (p : Lattice → I → ℝ) (t : ℝ) (w : Lattice → ℝ) (R D ε : ℝ)
    (hzero : u.sum (fun _ a => a) = 0)
    (_hR : 0 ≤ R) (_hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hrow : ∀ x ∈ u.support, ∑ v, |p x v| ≤ R)
    (hdiff : ∀ x ∈ u.support, ∑ v, |p x v-p 0 v| ≤ D)
    (hw : ∀ x ∈ u.support, |w x-t| ≤ ε) :
    (∑ v, |∑ x ∈ u.support, u x*p x v|) ≤ mass u * D ∧
    (∑ v, |∑ x ∈ u.support, u x*(w x-t)*p x v|) ≤ mass u*ε*R := by
  have he (v : I) : (∑ x ∈ u.support, u x*p x v) =
      ∑ x ∈ u.support, u x*(p x v-p 0 v) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    change ∑ x ∈ u.support,u x = 0 at hzero
    rw [hzero,zero_mul,sub_zero]
  constructor
  · simp_rw [he]
    calc
      _ ≤ ∑ v, ∑ x ∈ u.support, |u x| *|p x v-p 0 v| := by
        exact Finset.sum_le_sum fun v _ => by
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
            (fun x => u x*(p x v-p 0 v)) u.support
      _ = ∑ x ∈ u.support, |u x| * ∑ v, |p x v-p 0 v| := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ _ := by
        rw [mass,Finsupp.sum,Finset.sum_mul]
        exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hdiff x hx) (abs_nonneg _)
  · calc
      _ ≤ ∑ v, ∑ x ∈ u.support, |u x| *ε*|p x v| := by
        refine Finset.sum_le_sum fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun x hx => ?_
        rw [abs_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw x hx) (abs_nonneg _))
          (abs_nonneg _)
      _ = ∑ x ∈ u.support, |u x| *ε*(∑ v, |p x v|) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ _ := by
        rw [mass,Finsupp.sum,Finset.sum_mul,Finset.sum_mul]
        exact Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hrow x hx) (by positivity)

end

end SigmaModel.SpinAccumulation

