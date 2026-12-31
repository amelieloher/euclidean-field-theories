module

public import SigmaModel.Proofs.Spin.Source.VarianceTail
public import SigmaModel.Proofs.Spin.Source.VarianceFinite

/-!
# The variance comparison for the restored input row
L3494. The error is the sum of the two row-restoration errors and the
periodic kernel error on the short supported pairs.
-/

public section

namespace SigmaModel.SpinSource

/-- Compare the variance of the pushed sharp row with its actual plane
counterpart, using only bounds on supported pairs. -/
theorem sharp_variance_match {G : Type} [Fintype G] {o : Lattice} {r : ℕ}
    (x : spinWindow o r) (hx : x.1 = o)
    (p : Lattice → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hp : StarLe c o p C) (hm : HasSum p 1)
    (q : G → ℝ) (ι : spinWindow o r → G)
    (hread : ∀ f : G → ℝ, (∑ j, q j * f j) =
      ∑ i : spinWindow o r, spinSharp x r p i * f (ι i))
    (K : Lattice → Lattice → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ x y, |K x y| ≤ B) (J : G → G → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hnear : ∀ u v : spinWindow o r,
      spinSharp x r p u ≠ 0 → spinSharp x r p v ≠ 0 →
        |J (ι u) (ι v) - K u.1 v.1| ≤ ε) :
    |(∑ u, ∑ v, q u * J u v * q v) - ∑' u, ∑' v, p u * K u v * p v| ≤
      ε * (1 + 2 * C) ^ 2 +
        2 * B * (1 + 3 * C) * (C * Real.exp (-c * ((r : ℝ) / 10))) := by
  rw [pushed_quadratic _ q ι hread J]
  let A := ∑ u : spinWindow o r, ∑ v : spinWindow o r,
    spinSharp x r p u * K u.1 v.1 * spinSharp x r p v
  have hA := finite_quadratic_error (spinSharp x r p)
    (fun u v => J (ι u) (ι v)) (fun u v => K u.1 v.1) ε hnear
  have hM := SpinLinearBounds.sharp_abs (r := (r : ℝ)) x hc (by rwa [hx]) hm
  have hA' := hA.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hM 2) hε)
  have hP := sharp_variance_planar x hx p hc hC hp hm K B hB hK
  rw [show (∑ u : spinWindow o r, ∑ v : spinWindow o r,
      spinSharp x r p u * J (ι u) (ι v) * spinSharp x r p v) -
      (∑' u, ∑' v, p u * K u v * p v) =
      ((∑ u : spinWindow o r, ∑ v : spinWindow o r,
        spinSharp x r p u * J (ι u) (ι v) * spinSharp x r p v) - A) +
        (A - ∑' u, ∑' v, p u * K u v * p v) by ring]
  exact (abs_add_le _ _).trans (add_le_add hA' hP)

end SigmaModel.SpinSource
