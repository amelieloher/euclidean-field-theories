module

public import SigmaModel.Proofs.Euclid.Radius.CoordinateCalculus
public import SigmaModel.Statements.Euclid.Inverse

/-!
# Coercivity of the weighted radial gradient
P2:L2542–2545, via Hessian conjugation and a segment mean value estimate.
-/

public section

open Finset
open SigmaModel.Bg.Homotopy

namespace SigmaModel.EuclidRadius

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] [Fintype ι] in
theorem site_dot_le (v w : EuclidCoords ι d) (x : ι) :
    (∑ k, v (x,k) * w (x,k)) ≤ ‖euclidSite v x‖ * ‖euclidSite w x‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => v (x,k)) (fun k => w (x,k))
  rwa [← site_sq v x, ← site_sq w x, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h

private theorem segment_deriv (W : EuclidCoords ι d → ℝ) (hW : Bg.HasPolynomialJets W)
    (m : ι → ℝ) (z0 v : EuclidCoords ι d) (t : ℝ) :
    HasDerivAt (fun t => ∑ c, m c.1 * v c * euclidGrad W (z0 + t • v) c)
      (∑ c, ∑ e, m c.1 * v c * euclidHess W (z0 + t • v) c e * v e) t := by
  have hv : HasDerivAt (fun t : ℝ => z0 + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z0
  apply HasDerivAt.fun_sum
  intro c _
  let f := Bg.coordDeriv c W
  have hf := ((jets_coordDeriv hW c).1.differentiable (by simp) (z0 + t • v)).hasFDerivAt
  have h := (hf.comp_hasDerivAt t hv).const_mul (m c.1 * v c)
  change HasDerivAt (fun t => m c.1 * v c * euclidGrad W (z0+t • v) c)
    (m c.1 * v c * fderiv ℝ f (z0+t • v) v) t at h
  convert h using 1
  rw [fderiv_apply_coords, mul_sum]
  apply sum_congr rfl
  intro e _
  change _ = m c.1 * v c * (v e * euclidHess W (z0 + t • v) c e)
  ring

private theorem weighted_hess (hc : EuclidConjugation.Stmt) [PseudoMetricSpace ι]
    (γ a M : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ)
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M) (y : ι)
    (z v : EuclidCoords ι d) :
    γ/2 * (∑ c, Real.exp (-euclidRate γ a M * dist c.1 y) * v c ^ 2) ≤
      ∑ c, ∑ e, Real.exp (-euclidRate γ a M * dist c.1 y) *
        v c * euclidHess W z c e * v e := by
  let r := euclidRate γ a M
  let w := fun x : ι => -r * dist x y / 2
  have hr : 0 ≤ r := le_min hB.1.le (Real.sqrt_nonneg _)
  have hw (x x' : ι) : |w x - w x'| ≤ r * dist x x' := by
    have heq : w x - w x' = -r * (dist x y - dist x' y) / 2 := by dsimp [w]; ring
    rw [heq, abs_div, abs_mul, abs_neg, abs_of_nonneg hr, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h := mul_le_mul_of_nonneg_left (abs_dist_sub_le x x' y) hr
    linarith [mul_nonneg hr (dist_nonneg (x := x) (y := x'))]
  let u := fun c : EuclidCoord ι d => Real.exp (w c.1) * v c
  have he (c : EuclidCoord ι d) : Real.exp (2 * w c.1) = Real.exp (-r * dist c.1 y) := by
    congr 1
    dsimp [w]
    ring
  have hu (c : EuclidCoord ι d) : u c ^ 2 = Real.exp (-r * dist c.1 y) * v c ^ 2 := by
    rw [← he, show 2 * w c.1 = w c.1 + w c.1 by ring, Real.exp_add]
    dsimp [u]
    ring
  have hpair (c e : EuclidCoord ι d) :
      Real.exp (w c.1 - w e.1) * u c * euclidHess W z c e * u e =
        Real.exp (-r * dist c.1 y) * v c * euclidHess W z c e * v e := by
    rw [← he, show 2 * w c.1 = (w c.1 - w e.1) + w c.1 + w e.1 by ring,
      Real.exp_add, Real.exp_add]
    dsimp [u]
    ring
  have h := hc d γ a M W B hW hB w hw z u
  simpa only [hu, hpair] using h

private theorem weighted_increment (hc : EuclidConjugation.Stmt) [PseudoMetricSpace ι]
    (γ a M : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ)
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M) (y : ι)
    (z z0 : EuclidCoords ι d) :
    let m := fun x => Real.exp (-euclidRate γ a M * dist x y)
    γ/2 * euclidRadiusSq m z z0 ≤
      (∑ c, m c.1 * (z c - z0 c) * euclidGrad W z c) -
      (∑ c, m c.1 * (z c - z0 c) * euclidGrad W z0 c) := by
  dsimp only
  let m := fun x : ι => Real.exp (-euclidRate γ a M * dist x y)
  let v := z-z0
  let F := fun t : ℝ => ∑ c, m c.1 * v c * euclidGrad W (z0 + t • v) c
  have hd t := segment_deriv W hW.2.1 m z0 v t
  have hdiff : Differentiable ℝ F := fun t => (hd t).differentiableAt
  have hderiv (t : ℝ) : γ/2 * euclidRadiusSq m z z0 ≤ deriv F t := by
    rw [(hd t).deriv, radius_eq]
    exact weighted_hess hc γ a M W B hW hB y (z0 + t • v) v
  have h := mul_sub_le_image_sub_of_le_deriv hdiff hderiv (x := 0) (y := 1) (by norm_num)
  have hF0 : F 0 = ∑ c, m c.1 * (z c-z0 c) * euclidGrad W z0 c := by simp [F, v]
  have hF1 : F 1 = ∑ c, m c.1 * (z c-z0 c) * euclidGrad W z c := by
    simp [F, v]
  simpa only [hF0, hF1, sub_zero, mul_one] using h

theorem weighted_radial_gradient (hc : EuclidConjugation.Stmt) [PseudoMetricSpace ι]
    (γ a M : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ)
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M)
    (y : ι) (z z0 : EuclidCoords ι d) (D S : ℝ)
    (hgrad : ∀ x, ‖euclidSite (euclidGrad W z0) x‖ ≤ D)
    (hsum : ∑ x, Real.exp (-euclidRate γ a M * dist x y) ≤ S) :
    let m := fun x => Real.exp (-euclidRate γ a M * dist x y)
    γ/4 * euclidRadiusSq m z z0 - S*D^2/γ ≤
      ∑ c, m c.1 * (z c-z0 c) * euclidGrad W z c := by
  dsimp only
  let m : ι → ℝ := fun x => Real.exp (-euclidRate γ a M * dist x y)
  have hγ := hW.1
  have hsite (x : ι) :
      -(γ/4 * ‖euclidSite (z-z0) x‖^2 + D^2/γ) ≤
        ∑ k, (z (x,k)-z0 (x,k)) * euclidGrad W z0 (x,k) := by
    have h := site_dot_le (-(z-z0)) (euclidGrad W z0) x
    have hneg : euclidSite (-(z-z0)) x = -euclidSite (z-z0) x := by
      ext k
      rfl
    rw [hneg, norm_neg] at h
    simp only [Pi.neg_apply, Pi.sub_apply, neg_mul, sum_neg_distrib] at h
    have hprod := mul_le_mul_of_nonneg_left (hgrad x) (norm_nonneg (euclidSite (z-z0) x))
    have hy : ‖euclidSite (z-z0) x‖ * D ≤
        γ/4 * ‖euclidSite (z-z0) x‖^2 + D^2/γ := by
      apply sub_nonneg.mp
      calc
        0 ≤ (γ * ‖euclidSite (z-z0) x‖ / 2 - D)^2 / γ :=
          div_nonneg (sq_nonneg _) hγ.le
        _ = _ := by field_simp; ring
    linarith
  have hbase : -(γ/4 * euclidRadiusSq m z z0 + S*D^2/γ) ≤
      ∑ c, m c.1 * (z c-z0 c) * euclidGrad W z0 c := by
    have h := sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left (hsite x) (Real.exp_pos (-euclidRate γ a M * dist x y)).le
    change (∑ x, m x * -(γ/4 * ‖euclidSite (z-z0) x‖^2 + D^2/γ)) ≤ _ at h
    have heq : (∑ x, m x * -(γ/4 * ‖euclidSite (z-z0) x‖^2 + D^2/γ)) =
        -(γ/4 * euclidRadiusSq m z z0 + (∑ x, m x)* (D^2/γ)) := by
      rw [euclidRadiusSq, mul_sum, sum_mul, ← sum_add_distrib, ← sum_neg_distrib]
      exact sum_congr rfl (fun x _ => by ring)
    rw [heq] at h
    have hS := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ D^2/γ)
    rw [Fintype.sum_prod_type]
    simp_rw [mul_assoc, ← mul_sum]
    change _ ≤ ∑ x, m x * ∑ k, (z (x,k)-z0 (x,k)) * euclidGrad W z0 (x,k)
    change _ ≤ ∑ x, m x * ∑ k, (z (x,k)-z0 (x,k)) * euclidGrad W z0 (x,k) at h
    change (∑ x, m x) * (D^2/γ) ≤ _ at hS
    rw [mul_div_assoc]
    linarith
  have h := weighted_increment hc γ a M W B hW hB y z z0
  dsimp only at h
  change γ/2 * euclidRadiusSq m z z0 ≤ _ - _ at h
  change _ ≤ ∑ c, m c.1 * (z c-z0 c) * euclidGrad W z c
  linarith

end SigmaModel.EuclidRadius
