module

public import SigmaModel.Proofs.Spin.Source.VarianceTail
public import SigmaModel.Statements.Spin.Planar
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-!
# Mixed covariance of restored rows

L3688–L3691. The independent restoration errors of the two rows are
controlled by their absolute weighted tails.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open ObsTorus SpinSource

/-- Restoring the mass of two rows with different centres costs their
individual tails when the covariance kernel is uniformly bounded. -/
theorem sharp_bilinear_planar {o o' : Lattice} {r r' : ℕ}
    (x : spinWindow o r) (y : spinWindow o' r') (hx : x.1 = o) (hy : y.1 = o')
    (p q : Lattice → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hp : StarLe c o p C) (hq : StarLe c o' q C)
    (hpm : HasSum p 1)
    (K : Lattice → Lattice → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ u v, |K u v| ≤ B) :
    |(∑ u : spinWindow o r, ∑ v : spinWindow o' r',
      spinSharp x r p u * K u.1 v.1 * spinSharp y r' q v) -
      ∑' u, ∑' v, p u * K u v * q v| ≤
      2 * B * (1 + 2 * C) * (C * Real.exp (-c * ((r' : ℝ) / 10))) +
        2 * B * C * (C * Real.exp (-c * ((r : ℝ) / 10))) := by
  classical
  let S := spinWindow o r
  let S' := spinWindow o' r'
  let T := S.filter fun z => euclNorm (z - x.1) ≤ (r : ℝ) / 10
  let T' := S'.filter fun z => euclNorm (z - y.1) ≤ (r' : ℝ) / 10
  let δ := C * Real.exp (-c * ((r : ℝ) / 10))
  let δ' := C * Real.exp (-c * ((r' : ℝ) / 10))
  let u := spinSharp x r p
  let v := spinSharp y r' q
  let J (z : Lattice) := ∑ j : S', v j * K z j.1
  let I (z : Lattice) := ∑' j, q j * K z j
  obtain ⟨hpa, _⟩ := star_abs_mass hc o p hp
  obtain ⟨hqa, habs⟩ := star_abs_mass hc o' q hq
  have ht := (star_tail hc o p hp T (sharp_omitted_distance x hx)).2
  have ht' := (star_tail hc o' q hq T' (sharp_omitted_distance y hy)).2
  have hsharp := SpinLinearBounds.sharp_abs (r := (r : ℝ)) x hc (by rwa [hx]) hpm
  have hJ (z : Lattice) : |J z - I z| ≤ 2 * B * δ' := by
    have H := mass_restored_tail q hqa T' y.1 (K z) B hB
      (fun j => by simpa only [Real.norm_eq_abs] using hK z j)
    rw [← sharp_sum_restored y r' q (K z)] at H
    simpa only [Real.norm_eq_abs, smul_eq_mul, abs_sub_comm, J, I, v] using
      H.trans (mul_le_mul_of_nonneg_left ht' (by positivity))
  have hI (z : Lattice) : |I z| ≤ B * C := by
    have hs : Summable (fun j => |q j * K z j|) :=
      (hqa.mul_right B).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hK z j) (abs_nonneg _)
    have H : |I z| ≤ ∑' j, |q j * K z j| := by
      simpa only [I, Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (show Summable (fun j => ‖q j * K z j‖) from by
          simpa only [Real.norm_eq_abs] using hs)
    refine H.trans ((hs.tsum_le_tsum (fun j => ?_) (hqa.mul_right B)).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hK z j) (abs_nonneg _)
    · rw [tsum_mul_right, mul_comm B]
      exact mul_le_mul_of_nonneg_right habs hB
  have hi : |(∑ z : S, u z * I z.1) - ∑' z, p z * I z| ≤ 2 * (B * C) * δ := by
    have H := mass_restored_tail p hpa T x.1 I (B * C) (by positivity)
      (fun z => by simpa only [Real.norm_eq_abs] using hI z)
    rw [← sharp_sum_restored x r p I] at H
    simpa only [Real.norm_eq_abs, smul_eq_mul, abs_sub_comm, u] using
      H.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hu : |(∑ z : S, u z * J z.1) - ∑ z : S, u z * I z.1| ≤
      (1 + 2 * C) * (2 * B * δ') := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    calc
      _ ≤ ∑ z : S, |u z| * (2 * B * δ') := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hJ z.1) (abs_nonneg _)
      _ = (∑ z : S, |u z|) * (2 * B * δ') := by rw [← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsharp (by dsimp [δ']; positivity)
  have he₁ : (∑ i : S, ∑ j : S', u i * K i.1 j.1 * v j) = ∑ i : S, u i * J i.1 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [J]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have he₂ : (∑' i, ∑' j, p i * K i j * q j) = ∑' i, p i * I i := by
    apply tsum_congr
    intro i
    dsimp only [I]
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring
  change |(∑ i : S, ∑ j : S', u i * K i.1 j.1 * v j) -
      ∑' i, ∑' j, p i * K i j * q j| ≤ _
  rw [he₁, he₂, show (∑ z : S, u z * J z.1) - (∑' z, p z * I z) =
    ((∑ z : S, u z * J z.1) - ∑ z : S, u z * I z.1) +
      ((∑ z : S, u z * I z.1) - ∑' z, p z * I z) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hu hi).trans_eq (by dsimp [δ, δ']; ring))

/-- A pointwise comparison of two kernels on the nonzero parts of a
pair of rows controls their bilinear forms. -/
theorem finite_bilinear_kernel_error {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (K K' : I → J → ℝ) (ε : ℝ)
    (h : ∀ i j, p i ≠ 0 → q j ≠ 0 → |K i j - K' i j| ≤ ε) :
    |(∑ i, ∑ j, p i * K i j * q j) - (∑ i, ∑ j, p i * K' i j * q j)| ≤
      ε * (∑ i, |p i|) * (∑ j, |q j|) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, |p i * (K i j - K' i j) * q j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |p i| * ε * |q j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hi : p i = 0
      · simp [hi]
      by_cases hj : q j = 0
      · simp [hj]
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h i j hi hj) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring

end SigmaModel.SpinCovarianceProof
