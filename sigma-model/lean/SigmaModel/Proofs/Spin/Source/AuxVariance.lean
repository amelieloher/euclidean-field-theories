module

public import SigmaModel.Proofs.Spin.Source.AuxVarianceGeometry
public import SigmaModel.Proofs.Spin.Source.VarianceMatch

/-!
# The actual folded variance correction
L3494. The variance of the pushed sharp input row is exponentially
close to its planar covariance quadratic form, with explicit uniform
constants.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus SpinContraction
open scoped Matrix

private theorem sharp_nonzero_short {o : Lattice} {r : ℕ} (x : spinWindow o r)
    (hx : x.1 = o) (p : Lattice → ℝ) (y : spinWindow o r)
    (hy : spinSharp x r p y ≠ 0) : euclNorm (y.1 - o) ≤ (r : ℝ) / 10 := by
  by_cases hyx : y = x
  · rw [hyx, hx]
    simp [euclNorm]
    positivity
  by_contra! hd
  apply hy
  simp [spinSharp, hyx, hx, not_le.mpr hd]

/-- The scalar variance of the selected input row in the auxiliary law. -/
theorem aux_variance_match {L r n : ℕ} [NeZero L] {g : StepGrid}
    (hg : g.IsLawful) (hside : g.side = L) (hr : L ≤ r)
    (D : SpinAuxiliary L r n) (K : Lattice → Lattice → ℝ)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hK : KernelLe (fun u v => euclNorm (u - v)) a K B B)
    (ht : ∀ x y Z, K (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = K x y)
    (hfold : D.ops.cov = foldKernel ((spinAux L r).per 0).lift
      ((spinAux L r).per 0).proj K)
    (o : Lattice) (x : spinWindow o r) (hx : x.1 = o)
    (p : Lattice → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hp : StarLe c o p C) (hm : HasSum p 1)
    (q : (spinAux L r).Grp 0 → ℝ)
    (hread : ∀ f : (spinAux L r).Grp 0 → ℝ, (∑ j, q j * f j) =
      ∑ i : spinWindow o r, spinSharp x r p i * f (inputLabel g o i.1)) :
    |(∑ u, ∑ v, q u * D.ops.cov u v * q v) - ∑' u, ∑' v, p u * K u v * p v| ≤
      (Real.exp (-a * (r : ℝ)) * B) * (1 + 2 * C) ^ 2 +
        2 * B * (1 + 3 * C) * (C * Real.exp (-c * ((r : ℝ) / 10))) := by
  have hpt (u v : Lattice) : |K u v| ≤ B := by
    obtain ⟨hs, hb⟩ := hK.1 u
    have hh := (hs.le_tsum v fun y _ => by positivity).trans hb
    rw [Real.norm_eq_abs] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg ha.le (euclNorm_nonneg _)))).trans hh
  refine sharp_variance_match x hx p hc hC hp hm q (fun i => inputLabel g o i.1)
    hread K B hB hpt D.ops.cov _ (by positivity) (fun u v hu hv => ?_)
  rw [hfold]
  exact aux_covariance_short_error hg hside hr K ha.le hK ht o u.1 v.1
    (sharp_nonzero_short x hx p u hu) (sharp_nonzero_short x hx p v hv)

end SigmaModel.SpinSource
