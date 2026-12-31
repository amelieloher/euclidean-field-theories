module

public import SigmaModel.Statements.Euclid.Gibbs
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# Polynomial radius tests
The weighted square radius in P2:L2542–2546 and the penalty tests in P2:L2552.
-/

public section

open Finset
open SigmaModel.Bg.Homotopy

namespace SigmaModel.EuclidRadius

variable {ι : Type} [Fintype ι] {d : ℕ}

omit [Fintype ι] in
theorem site_sq (z : EuclidCoords ι d) (x : ι) :
    ‖euclidSite z x‖ ^ 2 = ∑ k, z (x,k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclidSite, Real.norm_eq_abs, sq_abs]

theorem radius_eq (m : ι → ℝ) (z z0 : EuclidCoords ι d) :
    euclidRadiusSq m z z0 = ∑ c : EuclidCoord ι d, m c.1 * (z c - z0 c) ^ 2 := by
  simp only [euclidRadiusSq, site_sq, Pi.sub_apply, Finset.mul_sum]
  rw [Fintype.sum_prod_type]

theorem radius_nonneg (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (z z0 : EuclidCoords ι d) :
    0 ≤ euclidRadiusSq m z z0 :=
  sum_nonneg (fun x _ => mul_nonneg (hm x) (sq_nonneg _))

theorem jets_pow {I : Type*} [Fintype I] {f : (I → ℝ) → ℝ}
    (hf : Bg.HasPolynomialJets f) (k : ℕ) : Bg.HasPolynomialJets (fun z => f z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (jets_const (ι := I) 1)
  | succ k ih =>
    convert jets_mul ih hf using 1
    ext z
    simp only [Pi.mul_apply, pow_succ]

theorem radius_jets (m : ι → ℝ) (z0 : EuclidCoords ι d) :
    Bg.HasPolynomialJets (fun z => euclidRadiusSq m z z0) := by
  have h := jets_sum univ (f := fun c : EuclidCoord ι d =>
    fun z => m c.1 * (z c - z0 c) ^ 2) fun c _ =>
      jets_mul (jets_const _) (jets_pow (jets_sub (jets_proj c) (jets_const _)) 2)
  convert h using 1
  ext z
  rw [radius_eq, Finset.sum_apply]

end SigmaModel.EuclidRadius
