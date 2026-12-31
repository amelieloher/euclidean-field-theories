module

public import SigmaModel.Proofs.Bg.Sphere.Moments.Pairings
public import SigmaModel.Proofs.Bg.Sphere.Moments.Radial
public import SigmaModel.Proofs.Bg.Sphere.Moments.Signs

/-! # SphereMoments (L7811) -/

public section

open Finset MeasureTheory Matrix

namespace SigmaModel.Bg

private theorem sphere_odd_coordinate_product {n : ℕ} (k : ℕ)
    (i : Fin (2 * k + 1) → Fin n) :
    (∫ q : Sph n, ∏ j, (q : Amb n) (i j) ∂sphUnif n) = 0 := by
  refine SphereMomentProof.integral_eq_zero_of_rotation (LinearIsometryEquiv.neg ℝ) _ ?_
  intro q
  change (∏ j, -(q : Amb n) (i j)) = -(∏ j, (q : Amb n) (i j))
  calc
    _ = ∏ j, (-1 : ℝ) * (q : Amb n) (i j) :=
      prod_congr rfl fun _ _ => neg_eq_neg_one_mul _
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_succ, pow_mul]
      norm_num

theorem SphereMoments.proof : SphereMoments.Stmt := by
  intro n hn
  refine ⟨sphere_odd_coordinate_product, ?_⟩
  intro k i pairings
  let f (x : Amb n) : ℝ := ∏ j, x (i j)
  have hf (r : ℝ) (q : Sph n) (_ : 0 < r) : f (r • q.1) = r ^ (2 * k) • f q.1 := by
    simp [f, PiLp.smul_apply, prod_mul_distrib, smul_eq_mul]
  have h := SphereMomentProof.integral_even_homogeneous hn k f hf
  change (∫ x, ∏ j, x (i j) ∂gaussianCoords 0 (1 : Matrix (Fin n) (Fin n) ℝ)) =
    sphereMomentDenom n k * (∫ q : Sph n, ∏ j, q.1 (i j) ∂sphUnif n) at h
  rw [WickPairings.moment _ Matrix.PosSemidef.one i univ,
    SphereMomentProof.sumWeights_one_eq_card] at h
  have hd : 0 < sphereMomentDenom n k := by
    unfold sphereMomentDenom
    exact prod_pos fun j _ => by positivity
  apply (eq_div_iff hd.ne').mpr
  rw [mul_comm]
  convert h.symm using 2
  exact congrArg Finset.card (by ext σ; simp [pairings])

end SigmaModel.Bg
