module

public import SigmaModel.Proofs.Spin.Source.SharpIdentity
public import SigmaModel.Proofs.Spin.Source.RowTail

/-!
# Restoring the two row masses in the variance
L3494. Replacing each infinite row by its sharp finite version costs
only its exponential tail, for any uniformly bounded kernel.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus

/-- The absolute unweighted mass of a StarLe row. -/
theorem star_abs_mass {c C : ℝ} (hc : 0 < c) (o : Lattice)
    (p : Lattice → ℝ) (hp : StarLe c o p C) :
    Summable (fun x => |p x|) ∧ (∑' x, |p x|) ≤ C := by
  have h (S : Finset Lattice) : ∑ x ∈ S, |p x| ≤ C := by
    refine (Finset.sum_le_sum fun x _ => ?_).trans (hp S)
    have hd := euclNorm_nonneg (x - o)
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp (mul_nonneg hc.le hd))
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) h, Real.tsum_le_of_sum_le
    (fun _ => abs_nonneg _) h⟩

/-- The variance of the mass-restored finite row differs from the infinite
quadratic form only by its two discarded tails. -/
theorem sharp_variance_planar {o : Lattice} {r : ℕ} (x : spinWindow o r)
    (hx : x.1 = o) (p : Lattice → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hp : StarLe c o p C) (hm : HasSum p 1) (K : Lattice → Lattice → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y, |K x y| ≤ B) :
    |(∑ u : spinWindow o r, ∑ v : spinWindow o r,
      spinSharp x r p u * K u.1 v.1 * spinSharp x r p v) -
        ∑' u, ∑' v, p u * K u v * p v| ≤
      2 * B * (1 + 3 * C) * (C * Real.exp (-c * ((r : ℝ) / 10))) := by
  classical
  let S := spinWindow o r
  let T := S.filter fun y => euclNorm (y - x.1) ≤ (r : ℝ) / 10
  let q := spinSharp x r p
  let U (z : Lattice) := ∑ y : S, q y * K z y.1
  let I (z : Lattice) := ∑' y, p y * K z y
  let δ := C * Real.exp (-c * ((r : ℝ) / 10))
  obtain ⟨hpa, habs⟩ := star_abs_mass hc o p hp
  have htail := (star_tail hc o p hp T (sharp_omitted_distance x hx)).2
  have hq := SpinLinearBounds.sharp_abs (r := (r : ℝ)) x hc (by rwa [hx]) hm
  have hU (z : Lattice) : |U z - I z| ≤ 2 * B * δ := by
    have H := mass_restored_tail p hpa T x.1 (K z) B hB
      (fun y => by simpa only [Real.norm_eq_abs] using hK z y)
    rw [← sharp_sum_restored x r p (K z)] at H
    simpa only [Real.norm_eq_abs, smul_eq_mul, abs_sub_comm, U, I, q] using
      H.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  have hI (z : Lattice) : |I z| ≤ B * C := by
    have hs : Summable (fun y => |p y * K z y|) :=
      (hpa.mul_right B).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hK z y) (abs_nonneg _)
    have H : |I z| ≤ ∑' y, |p y * K z y| := by
      simpa only [I, Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (show Summable (fun y => ‖p y * K z y‖) from by
          simpa only [Real.norm_eq_abs] using hs)
    refine H.trans ((hs.tsum_le_tsum (fun y => ?_) (hpa.mul_right B)).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hK z y) (abs_nonneg _)
    · rw [tsum_mul_right, mul_comm B]
      exact mul_le_mul_of_nonneg_right habs hB
  have hi : |(∑ z : S, q z * I z.1) - ∑' z, p z * I z| ≤ 2 * (B * C) * δ := by
    have H := mass_restored_tail p hpa T x.1 I (B * C) (by positivity)
      (fun y => by simpa only [Real.norm_eq_abs] using hI y)
    rw [← sharp_sum_restored x r p I] at H
    simpa only [Real.norm_eq_abs, smul_eq_mul, abs_sub_comm, q] using
      H.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  have hu : |(∑ z : S, q z * U z.1) - ∑ z : S, q z * I z.1| ≤
      (1 + 2 * C) * (2 * B * δ) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    calc
      _ ≤ ∑ z : S, |q z| * (2 * B * δ) := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hU z.1) (abs_nonneg _)
      _ = (∑ z : S, |q z|) * (2 * B * δ) := by rw [← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (by dsimp [δ]; positivity)
  have he₁ : (∑ u : S, ∑ v : S, q u * K u.1 v.1 * q v) = ∑ u : S, q u * U u.1 := by
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [U]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have he₂ : (∑' u, ∑' v, p u * K u v * p v) = ∑' u, p u * I u := by
    apply tsum_congr
    intro u
    dsimp only [I]
    rw [← tsum_mul_left]
    exact tsum_congr fun v => by ring
  change |(∑ u : S, ∑ v : S, q u * K u.1 v.1 * q v) -
    ∑' u, ∑' v, p u * K u v * p v| ≤ _
  rw [he₁, he₂, show (∑ z : S, q z * U z.1) - (∑' z, p z * I z) =
    ((∑ z : S, q z * U z.1) - ∑ z : S, q z * I z.1) +
      ((∑ z : S, q z * I z.1) - ∑' z, p z * I z) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hu hi).trans_eq (by dsimp [δ]; ring))

end SigmaModel.SpinSource
