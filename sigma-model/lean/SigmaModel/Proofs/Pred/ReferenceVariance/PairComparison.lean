module

public import SigmaModel.Proofs.Pred.ReferenceVariance.FourierPairs
public import SigmaModel.Proofs.Pred.Matrices.Covariance
public import SigmaModel.Proofs.Pred.ReferenceVariance.WeightedNumerator

/-! The covariance comparison for point-mass differences, P2:L5455–5458. -/

public section

namespace SigmaModel.Pred

open Compact Bg ObsTrace Finset
open scoped Matrix

private theorem pair_quadratic {X : Type} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (hs : M.transpose = M) (x y : X) :
    quadratic M (fun z => (if z = x then 1 else 0) - (if z = y then 1 else 0)) =
      M x x + M y y - 2 * M x y := by
  have hM : M y x = M x y := congrFun (congrFun hs x) y
  simp only [quadratic, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite,
    one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hM]
  ring

/-- Pointwise covariance comparison with the centered Green function. -/
theorem covariance_pair_le (g : Grid) (φ : ℝ → ℝ) (κ : Lattice → ℝ)
    (hs : Summable (fun z => |κ z|)) (he : ∀ z, κ (-z) = κ z)
    (hne : ∀ k : g.X, k ≠ 0 → formSymbol κ (torusMomentum k) ≠ 0)
    (hK : (planeFold g.fine (convKer κ)).PosSemidef)
    (hA : (g.A φ (planeFold g.fine (convKer κ))).PosDef)
    (x y : g.X) :
    let V := g.C φ (planeFold g.fine (convKer κ))
    V x x + V y y - 2 * V x y ≤
      2 * (∑ k ∈ univ.erase (0 : g.X),
        pairNumerator k x y / formSymbol κ (torusMomentum k)) / (g.fine : ℝ)^2 := by
  classical
  let K := planeFold g.fine (convKer κ)
  let V := g.C φ K
  let G := greenMatrix g.fine κ
  let f : g.X → ℝ := fun z => (if z = x then 1 else 0) - (if z = y then 1 else 0)
  let u : g.X → ℝ := fun z => G z x - G z y
  have hu : K *ᵥ u = f := fold_green_pair hs he hne x y
  have hV : V.transpose = V := by
    dsimp only [V, Grid.C, K]
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.inv.isHermitian
  have hG := green_symmetric (s := g.fine) κ
  have hg : G y x = G x y := congrFun (congrFun hG x) y
  have heval : ∑ z, f z * u z = G x x + G y y - 2 * G x y := by
    simp only [f, u, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, ite_true, hg]
    ring
  have H := CutCovarianceComparison.proof g φ K hK hA f u hu
  rw [heval, green_pair_value] at H
  rw [show quadratic V f = V x x + V y y - 2 * V x y from pair_quadratic V hV x y] at H
  simpa only [pairNumerator] using H

/-- Averaging the pair variances gives the variance after subtracting the weighted mean. -/
theorem weighted_covariance_pair {X : Type} [Fintype X] (V : Matrix X X ℝ)
    (f : X → ℝ) (hf : ∑ x, f x = 1) :
    (∑ x, f x * V x x) - quadratic V f =
      (∑ x, ∑ y, f x * f y * (V x x + V y y - 2 * V x y)) / 2 := by
  have he (x y : X) : f x * f y * (V x x + V y y - 2 * V x y) =
      (f x * V x x) * f y + f x * (f y * V y y) - 2 * (f x * V x y * f y) := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hf, mul_one,
    one_mul, quadratic]
  ring

/-- Transfer a pairwise covariance estimate to its probability-weighted Fourier sum. -/
theorem weighted_covariance_fourier_le {R : ℕ} [NeZero R]
    (V : Matrix (Site R R) (Site R R) ℝ) (f a : Site R R → ℝ)
    (hf : ∑ x, f x = 1) (hn : ∀ x, 0 ≤ f x)
    (h : ∀ x y, V x x + V y y - 2*V x y ≤
      2 * (∑ k ∈ univ.erase (0 : Site R R), pairNumerator k x y / a k) / (R : ℝ)^2) :
    (∑ x, f x * V x x) - quadratic V f ≤
      (∑ k ∈ univ.erase (0 : Site R R), (∑ x, ∑ y, f x*f y*pairNumerator k x y) / a k) /
        (R : ℝ)^2 := by
  classical
  let S := univ.erase (0 : Site R R)
  rw [weighted_covariance_pair V f hf]
  calc
    _ ≤ (∑ x, ∑ y, f x * f y *
      (2 * (∑ k ∈ S, pairNumerator k x y / a k) / (R : ℝ)^2)) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hn x) (hn y))
    _ = ∑ x, ∑ y, ∑ k ∈ S,
        f x*f y*pairNumerator k x y / a k / (R : ℝ)^2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro x _
      rw [sum_div]
      apply sum_congr rfl
      intro y _
      simp only [div_eq_mul_inv, mul_sum, sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ = ∑ k ∈ S, ∑ x, ∑ y,
        f x*f y*pairNumerator k x y / a k / (R : ℝ)^2 := by
      simp_rw [sum_comm (s := univ) (t := S)]
    _ = _ := by
      simp only [sum_div, S]

end SigmaModel.Pred
