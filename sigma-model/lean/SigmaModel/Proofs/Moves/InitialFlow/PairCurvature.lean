module

public import SigmaModel.Proofs.Moves.PairTrace.Flow
public import SigmaModel.Proofs.Geom.Flow.Constant

/-! Pair curvature for CompactInitialFlowTests, P2:L1592–1594. -/

public section

namespace SigmaModel.CompactInitialFlowTests

open Compact PairTrace Set
open scoped InnerProductSpace

noncomputable section

/-- The curvature along a projected pair flow in terms of its three scalar products. -/
@[expose] def pairCurvature (a b r c d : ℝ) : ℝ :=
  (a*r-b)*a*(1-c^2) + (b*r-a)*b*(1-d^2) -
    (a*c+b*d)*((a*r-b)*c + (b*r-a)*d)

private theorem alignment_derivative {n : ℕ} (a t : ℝ) (z u : Sph n) :
    HasDerivAt (fun t => ⟪(z : Amb n), projectedFlow a t z u⟫_ℝ)
      (a * (1 - ⟪(z : Amb n), projectedFlow a t z u⟫_ℝ ^ 2)) t := by
  convert (hasDerivAt_const t (z : Amb n)).inner ℝ (projectedFlow_deriv a t z u) using 1
  simp [inner_sub_right, real_inner_smul_right, pow_two]

/-- Second differentiation of the pair deficit, at any time of the flow. -/
theorem pairDeficit_hasDerivAt_deriv {n : ℕ} (a b t : ℝ) (z u v : Sph n) :
    let U := projectedFlow a t z u
    let V := projectedFlow b t z v
    HasDerivAt (deriv (pairDeficit a b z u v))
      (pairCurvature a b ⟪U, V⟫_ℝ ⟪(z : Amb n), U⟫_ℝ ⟪(z : Amb n), V⟫_ℝ) t := by
  let r := fun s => ⟪projectedFlow a s z u, projectedFlow b s z v⟫_ℝ
  let c := fun s => ⟪(z : Amb n), projectedFlow a s z u⟫_ℝ
  let d := fun s => ⟪(z : Amb n), projectedFlow b s z v⟫_ℝ
  let f := fun s => (a*r s-b)*c s + (b*r s-a)*d s
  have hf : deriv (pairDeficit a b z u v) = f :=
    funext fun s => (pairDeficit_deriv a b z u v s).deriv
  have hr : HasDerivAt r (-f t) t := by
    convert (pairDeficit_deriv a b z u v t).const_sub 1 using 1
    funext s
    simp [r, pairDeficit]
  rw [hf]
  convert (((hr.const_mul a).sub_const b).mul (alignment_derivative a t z u)).add
    (((hr.const_mul b).sub_const a).mul (alignment_derivative b t z v)) using 1
  simp only [r, c, d, f, pairCurvature]
  ring

private def curvaturePolynomial (x : Fin 5 → ℝ) : ℝ :=
  pairCurvature (x 0) (x 1) (x 2) (x 3) (x 4)

private theorem curvaturePolynomial_continuous : Continuous curvaturePolynomial := by
  unfold curvaturePolynomial pairCurvature
  fun_prop

private def curvatureInputs {n : ℕ} (a b t : ℝ) (z u v : Sph n) : Fin 5 → ℝ :=
  let U := projectedFlow a t z u
  let V := projectedFlow b t z v
  ![a, b, ⟪U, V⟫_ℝ, ⟪(z : Amb n), U⟫_ℝ, ⟪(z : Amb n), V⟫_ℝ]

private theorem curvatureInputs_eval {n : ℕ} (a b t : ℝ) (z u v : Sph n) :
    curvaturePolynomial (curvatureInputs a b t z u v) =
      deriv (deriv (pairDeficit a b z u v)) t := by
  rw [(pairDeficit_hasDerivAt_deriv a b t z u v).deriv]
  simp [curvaturePolynomial, curvatureInputs]

private theorem curvatureInputs_mem {n : ℕ} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (t : ℝ) (z u v : Sph n) :
    curvatureInputs a b t z u v ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hinner (p q : Amb n) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
      |⟪p, q⟫_ℝ| ≤ 1 := by
    simpa only [hp, hq, one_mul] using abs_real_inner_le_norm p q
  have hU := projectedFlow_norm a t z u
  have hV := projectedFlow_norm b t z v
  have hz : ‖(z : Amb n)‖ = 1 := by simp
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [curvatureInputs]
  · exact (abs_of_nonneg ha.1).trans_le ha.2
  · exact (abs_of_nonneg hb.1).trans_le hb.2
  · exact hinner _ _ hU hV
  · exact hinner _ _ hz hU
  · exact hinner _ _ hz hV

private theorem projectedFlow_displacement {n : ℕ} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (t : ℝ) (z u : Sph n) : ‖projectedFlow a t z u - projectedFlow a 0 z u‖ ≤ |t| := by
  obtain ⟨F, hF, _, h⟩ := ProjectedConstantFlow.proof n
  have he : (fun s => F ((a, s), ((z : Amb n), (u : Amb n)))) =
      fun s => projectedFlow a s z u := funext fun s => hF a s z u
  have hnorm (s : ℝ) : ‖deriv (fun s => projectedFlow a s z u) s‖ ≤ 1 := by
    have hs := (h a s z u).2.2.2.2.2
    rw [he] at hs
    exact hs.trans ((abs_of_nonneg ha.1).trans_le ha.2)
  simpa only [one_mul, sub_zero, Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (x := 0) (y := t)
      (fun s _ => (projectedFlow_deriv a s z u).differentiableAt)
      (fun s _ => hnorm s) convex_univ trivial trivial)

private theorem inner_change_bound {n : ℕ} (x x' y y' : Amb n) (hx : ‖x'‖ = 1)
    (hy : ‖y‖ = 1) :
    |⟪x, y⟫_ℝ - ⟪x', y'⟫_ℝ| ≤ ‖x - x'‖ + ‖y - y'‖ := by
  rw [show ⟪x, y⟫_ℝ - ⟪x', y'⟫_ℝ =
      ⟪x - x', y⟫_ℝ + ⟪x', y - y'⟫_ℝ by
        rw [inner_sub_left, inner_sub_right]; ring]
  refine (abs_add_le _ _).trans ?_
  simpa only [hx, hy, mul_one, one_mul] using
    add_le_add (abs_real_inner_le_norm (x - x') y) (abs_real_inner_le_norm x' (y - y'))

private theorem curvatureInputs_dist {n : ℕ} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (t : ℝ) (z u v : Sph n) :
    dist (curvatureInputs a b t z u v) (curvatureInputs a b 0 z u v) ≤ 2 * |t| := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  have hU := projectedFlow_displacement ha t z u
  have hV := projectedFlow_displacement hb t z v
  have hz : ‖(z : Amb n)‖ = 1 := by simp
  let U := fun s => projectedFlow a s z u
  let V := fun s => projectedFlow b s z v
  have hpos := abs_nonneg t
  have hUV : |⟪U t, V t⟫_ℝ - ⟪U 0, V 0⟫_ℝ| ≤ 2 * |t| :=
    (inner_change_bound (U t) (U 0) (V t) (V 0) (projectedFlow_norm a 0 z u)
      (projectedFlow_norm b t z v)).trans
        (add_le_add (show ‖U t - U 0‖ ≤ |t| from hU)
          (show ‖V t - V 0‖ ≤ |t| from hV) |>.trans_eq (by ring))
  have halign (p p' : Amb n) (hp : ‖p - p'‖ ≤ |t|) :
      |⟪(z : Amb n), p⟫_ℝ - ⟪(z : Amb n), p'⟫_ℝ| ≤ 2 * |t| := by
    rw [← inner_sub_right]
    have hh := abs_real_inner_le_norm (z : Amb n) (p - p')
    rw [hz, one_mul] at hh
    linarith [hh.trans hp]
  have hc := halign (U t) (U 0) hU
  have hd := halign (V t) (V 0) hV
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i <;> simp [curvatureInputs]
  · exact hUV
  · exact hc
  · exact hd

/-- Pair curvatures have a uniform bound and a uniform modulus at time zero on
unit inputs and rates in `[0,1]`. -/
theorem pairDeficit_curvature_uniform (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      (∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        ∀ z u v : Sph n, |deriv (deriv (pairDeficit a b z u v)) 0| ≤ M) ∧
      ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ),
        ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        ∀ (z u v : Sph n) (t : ℝ), 0 ≤ t → t < d →
          |deriv (deriv (pairDeficit a b z u v)) t -
            deriv (deriv (pairDeficit a b z u v)) 0| < ε := by
  have hK := isCompact_closedBall (0 : Fin 5 → ℝ) 1
  obtain ⟨M, hM⟩ := hK.bddAbove_image curvaturePolynomial_continuous.abs.continuousOn
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro a b ha hb z u v
    rw [← curvatureInputs_eval a b 0 z u v]
    exact (hM (mem_image_of_mem _ (curvatureInputs_mem ha hb 0 z u v))).trans (le_max_right _ _)
  · intro ε hε
    obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous curvaturePolynomial_continuous.continuousOn) ε hε
    refine ⟨d / 2, by positivity, ?_⟩
    intro a b ha hb z u v t ht htd
    have htd' : 2 * |t| < d := by rw [abs_of_nonneg ht]; linarith
    have hdist := (curvatureInputs_dist ha hb t z u v).trans_lt htd'
    have hclose := hmod _ (curvatureInputs_mem ha hb t z u v)
      _ (curvatureInputs_mem ha hb 0 z u v) hdist
    simpa only [Real.dist_eq, curvatureInputs_eval] using hclose

end
end SigmaModel.CompactInitialFlowTests
