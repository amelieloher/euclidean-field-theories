module

public import SigmaModel.Proofs.Spin.SameAncestor.PushedRows
public import SigmaModel.Proofs.Spin.SameAncestor.VarianceTail

/-! L3723–L3725: signed row sums commute with restoration, with controlled
absolute mass on the plane and on each auxiliary quotient. -/

public section

namespace SigmaModel.SpinSameAncestor

open ObsTrace

theorem signed_row_mass {U : Type} (s : Finset U) (u : U → ℝ) (p : U → Lattice → ℝ)
    (hp : ∀ x ∈ s, HasSum (p x) 1) :
    HasSum (fun z => ∑ x ∈ s, u x*p x z) (∑ x ∈ s, u x) := by
  simpa only [mul_one] using (hasSum_sum (s := s) (fun x hx => (hp x hx).mul_left (u x)))

theorem signed_row_star {U : Type} (s : Finset U) (u : U → ℝ) (p : U → Lattice → ℝ)
    {c B : ℝ} {o : Lattice} (hB : 0 ≤ B) (hu : ∑ x ∈ s, |u x| ≤ 1)
    (hp : ∀ x ∈ s, StarLe c o (p x) B) :
    StarLe c o (fun z => ∑ x ∈ s, u x*p x z) B := by
  intro T
  calc
    _ ≤ ∑ z ∈ T, weight c (euclNorm (z-o)) * ∑ x ∈ s, |u x*p x z| :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs _ _) (weight_nonneg _ (Real.sqrt_nonneg _))
    _ = ∑ x ∈ s, |u x| * (∑ z ∈ T, weight c (euclNorm (z-o)) * |p x z|) := by
      simp_rw [abs_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    _ ≤ ∑ x ∈ s, |u x| * B :=
      Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hp x hx T) (abs_nonneg _)
    _ ≤ B := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hB hu

/-- Mass restoration is linear for any finite combination of mass-one rows. -/
theorem sharp_signed_row {U : Type} (s : Finset U) (u : U → ℝ) (p : U → Lattice → ℝ)
    (hp : ∀ x ∈ s, HasSum (p x) 1) {S : Finset Lattice} (o : S) (r : ℝ) :
    spinSharp o r (fun z => ∑ x ∈ s, u x*p x z) =
      fun y => ∑ x ∈ s, u x*spinSharp o r (p x) y := by
  classical
  funext y
  unfold spinSharp
  rw [(signed_row_mass s u p hp).tsum_eq]
  simp_rw [mul_add,Finset.sum_add_distrib]
  have h (z : S) : (if euclNorm (z.1-o.1) ≤ r/10 then ∑ x ∈ s, u x*p x z.1 else 0) =
      ∑ x ∈ s, u x*(if euclNorm (z.1-o.1) ≤ r/10 then p x z.1 else 0) := by
    split <;> simp_all
  simp_rw [h,mul_ite,mul_zero]
  congr 1
  by_cases hy : y = o
  · simp only [hy,ite_true]
    rw [Finset.sum_comm]
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    have ht : ∑ x ∈ s, u x*(∑' z, p x z) = ∑ x ∈ s, u x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(hp x hx).tsum_eq,mul_one]
    rw [ht]
    simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  · simp [hy]

theorem push_signed_row {U X Y : Type} [Fintype X] (s : Finset U) (u : U → ℝ)
    (p : U → X → ℝ) (ι : X → Y) :
    pushRow ι (fun z => ∑ x ∈ s, u x*p x z) =
      fun y => ∑ x ∈ s, u x*pushRow ι (p x) y := by
  classical
  funext y
  unfold pushRow
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

end SigmaModel.SpinSameAncestor
