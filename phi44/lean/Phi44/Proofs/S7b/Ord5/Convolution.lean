module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating a translated expectation

For (e.gauss), paper lines 1460–1463, the integration measure can
be held fixed and the affine mean put inside the integrand.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem ordFive_deriv_bound {F : (X → ℝ) → ℝ} (hF : HasBoundedHigherDerivs F) (k : ℕ) :
    ∃ B ≥ 0, ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ B * (1 + ‖x‖) ^ 2 := by
  obtain ⟨B, hB⟩ := hF.bounded 2 le_rfl
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 (x : X → ℝ) : ‖fderiv ℝ F x‖ ≤ ‖fderiv ℝ F 0‖ + B * ‖x‖ := by
    have hg : Differentiable ℝ (fderiv ℝ F) :=
      (hF.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp)
    have hL : ‖fderiv ℝ F x - fderiv ℝ F 0‖ ≤ B * ‖x‖ := by
      simpa only [sub_zero] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hg y) (fun y _ => by
          rw [← norm_iteratedFDeriv_one (fderiv ℝ F), norm_iteratedFDeriv_fderiv]
          exact hB y)
        (Set.mem_univ (0 : X → ℝ)) (Set.mem_univ x)
    exact (norm_le_norm_sub_add _ _).trans (by linarith only [hL])
  have h0 (x : X → ℝ) : ‖F x‖ ≤ ‖F 0‖ + (‖fderiv ℝ F 0‖ + B * ‖x‖) * ‖x‖ := by
    have hL := (convex_closedBall (0 : X → ℝ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (x := (0 : X → ℝ)) (y := x) (C := ‖fderiv ℝ F 0‖ + B * ‖x‖) (fun y _ => hF.contDiff.differentiable (by simp) y)
      (fun y hy => (h1 y).trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy) hB₀) _))
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_zero_right])
    rw [sub_zero] at hL
    exact (norm_le_norm_sub_add _ _).trans (by linarith only [hL])
  cases k with
  | zero =>
    refine ⟨‖F 0‖ + ‖fderiv ℝ F 0‖ + B, by positivity, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hn := norm_nonneg x
    nlinarith only [h0 x, mul_nonneg (norm_nonneg (F 0)) hn, mul_nonneg (norm_nonneg (F 0))
      (sq_nonneg ‖x‖), norm_nonneg (fderiv ℝ F 0), mul_nonneg (norm_nonneg (fderiv ℝ F 0)) hn,
      mul_nonneg (norm_nonneg (fderiv ℝ F 0)) (sq_nonneg ‖x‖),
      hB₀, mul_nonneg hB₀ hn]
  | succ k =>
    cases k with
    | zero =>
      refine ⟨‖fderiv ℝ F 0‖ + B, by positivity, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
      have hn := norm_nonneg x
      nlinarith only [h1 x, mul_nonneg (norm_nonneg (fderiv ℝ F 0)) hn,
        mul_nonneg (norm_nonneg (fderiv ℝ F 0)) (sq_nonneg ‖x‖),
        hB₀, mul_nonneg hB₀ hn, mul_nonneg hB₀ (sq_nonneg ‖x‖)]
    | succ k =>
      obtain ⟨D, hD⟩ := hF.bounded (k + 2) (by omega)
      have hd : 0 ≤ D := (norm_nonneg _).trans (hD 0)
      refine ⟨D, hd, fun x => (hD x).trans (le_mul_of_one_le_right hd ?_)⟩
      nlinarith only [norm_nonneg x, sq_nonneg ‖x‖]

/-- Every energy with bounded Hessian has at most exponential growth. -/
public theorem ordFive_hasExpGrowth {F : (X → ℝ) → ℝ} (hF : HasBoundedHigherDerivs F) :
    HasExpGrowth F := by
  obtain ⟨B, hB, h⟩ := ordFive_deriv_bound hF 0
  refine ⟨hF.contDiff.continuous, B, 2, fun x => ?_⟩
  have hb : (1 + ‖x‖) ^ 2 ≤ Real.exp (2 * ‖x‖) := by
    calc
      _ ≤ Real.exp ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp ‖x‖) 2
      _ = _ := by rw [pow_two, ← Real.exp_add, two_mul]
  exact (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h x :
    |F x| ≤ B * (1 + ‖x‖) ^ 2).trans (mul_le_mul_of_nonneg_left hb hB)

/-- Evaluate the iterated derivative of a translated expectation at fixed
directions. The moment assumption is imposed on the fixed measure. -/
public theorem ordFive_integral_shift {μ : Measure (X → ℝ)} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : X → ℝ => (1 + ‖x‖) ^ 2) μ)
    (L : (Y → ℝ) →L[ℝ] (X → ℝ)) {F : (X → ℝ) → ℝ} (hF : HasBoundedHigherDerivs F)
    (hs : ContDiff ℝ ∞ (fun z : Y → ℝ => ∫ x, F (x + L z) ∂μ))
    (k : ℕ) (z : Y → ℝ) (v : Fin k → Y → ℝ) :
    iteratedFDeriv ℝ k (fun z : Y → ℝ => ∫ x, F (x + L z) ∂μ) z v =
      ∫ x, iteratedFDeriv ℝ k F (x + L z) (fun i => L (v i)) ∂μ := by
  induction k generalizing z with
  | zero => simp only [iteratedFDeriv_zero_apply]
  | succ k ih =>
    let w : Fin k → X → ℝ := fun i => L (v i.succ)
    let A (y : X → ℝ) : (X → ℝ) →L[ℝ] ℝ :=
      fderiv ℝ (fun x => iteratedFDeriv ℝ k F x w) y
    let V (t : Y → ℝ) (x : X → ℝ) := iteratedFDeriv ℝ k F (x + L t) w
    let D (t : Y → ℝ) (x : X → ℝ) := (A (x + L t)).comp L
    have hFk : ContDiff ℝ ∞ (fun x => iteratedFDeriv ℝ k F x w) :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ w).contDiff.comp
        (hF.contDiff.iteratedFDeriv_right (by simp))
    have hD (t : Y → ℝ) (x : X → ℝ) : HasFDerivAt (fun y => V y x) (D t x) t := by
      have hh : HasFDerivAt (fun x => iteratedFDeriv ℝ k F x w) (A (x + L t)) (x + L t) :=
        (hFk.differentiable (by simp) (x + L t)).hasFDerivAt
      exact hh.comp t (L.hasFDerivAt.const_add x)
    have hDc (t : Y → ℝ) : Continuous (D t) := by
      have ha : Continuous (fun x => A (x + L t)) :=
        (hFk.continuous_fderiv (by simp)).comp (continuous_id.add continuous_const)
      exact ((ContinuousLinearMap.compL ℝ _ _ _).flip L).continuous.comp ha
    obtain ⟨B, hB, hBnd⟩ := ordFive_deriv_bound hF k
    obtain ⟨E, hE, hEnd⟩ := ordFive_deriv_bound hF (k + 1)
    let P := ∏ i, ‖w i‖
    have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hVbound (t : Y → ℝ) (x : X → ℝ) :
        ‖V t x‖ ≤ B * P * (1 + ‖x + L t‖) ^ 2 := by
      calc
        _ ≤ ‖iteratedFDeriv ℝ k F (x + L t)‖ * P :=
          (iteratedFDeriv ℝ k F (x + L t)).le_opNorm w
        _ ≤ _ := by
          rw [mul_right_comm B]
          exact mul_le_mul_of_nonneg_right (hBnd _) hP
    have hDbound (t : Y → ℝ) (x : X → ℝ) :
        ‖D t x‖ ≤ E * P * ‖L‖ * (1 + ‖x + L t‖) ^ 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      have hf := (hF.contDiff.differentiable_iteratedFDeriv (m := k)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (x + L t)
      have he : D t x u = iteratedFDeriv ℝ (k + 1) F (x + L t) (Fin.cons (L u) w) := by
        unfold D A
        rw [hf.iteratedFDeriv_succ_apply_left']
        rfl
      rw [he]
      calc
        _ ≤ ‖iteratedFDeriv ℝ (k + 1) F (x + L t)‖ * (‖L u‖ * P) := by
          simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using
            (iteratedFDeriv ℝ (k + 1) F (x + L t)).le_opNorm (Fin.cons (L u) w)
        _ ≤ (E * (1 + ‖x + L t‖) ^ 2) * ((‖L‖ * ‖u‖) * P) :=
          mul_le_mul (hEnd _) (mul_le_mul_of_nonneg_right (L.le_opNorm u) hP)
            (by positivity) (by positivity)
        _ = _ := by ring
    let R := ‖L‖ * (‖z‖ + 1)
    have hR : 0 ≤ R := by positivity
    have hball (t : Y → ℝ) (ht : t ∈ Metric.ball z 1) (x : X → ℝ) :
        (1 + ‖x + L t‖) ^ 2 ≤ ((1 + R) * (1 + ‖x‖)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      have htz : ‖t - z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
      have htn : ‖t‖ ≤ ‖z‖ + 1 := by linarith only [norm_le_norm_sub_add t z, htz]
      have hL := (L.le_opNorm t).trans (mul_le_mul_of_nonneg_left htn (norm_nonneg _))
      have hx := norm_add_le x (L t)
      dsimp [R] at hL ⊢
      nlinarith only [hL, hx, mul_nonneg hR (norm_nonneg x)]
    have hi (M : ℝ) : Integrable (fun x : X → ℝ => M * ((1 + R) * (1 + ‖x‖)) ^ 2) μ := by
      simpa only [mul_pow, ← mul_assoc] using hμ.const_mul (M * (1 + R) ^ 2)
    have hVi : Integrable (V z) μ :=
      (hi (B * P)).mono' ((hFk.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
        (Eventually.of_forall fun x => (hVbound z x).trans (mul_le_mul_of_nonneg_left
          (hball z (Metric.mem_ball_self zero_lt_one) x) (by positivity)))
    have hDi : Integrable (D z) μ :=
      (hi (E * P * ‖L‖)).mono' (hDc z).aestronglyMeasurable
        (Eventually.of_forall fun x => (hDbound z x).trans (mul_le_mul_of_nonneg_left
          (hball z (Metric.mem_ball_self zero_lt_one) x) (by positivity)))
    have hFdiff : HasFDerivAt (fun t => ∫ x, V t x ∂μ) (∫ x, D z x ∂μ) z :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (F := V)
      (Metric.ball_mem_nhds z zero_lt_one)
      (Eventually.of_forall fun t => (hFk.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      hVi (hDc z).aestronglyMeasurable
      (Eventually.of_forall fun x t ht => (hDbound t x).trans
        (mul_le_mul_of_nonneg_left (hball t ht x) (by positivity))) (hi (E * P * ‖L‖))
      (Eventually.of_forall fun x t _ => hD t x)
    have hd := (hs.differentiable_iteratedFDeriv (m := k)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) z
    rw [hd.iteratedFDeriv_succ_apply_left']
    have hv : (fun t => iteratedFDeriv ℝ k (fun z : Y → ℝ => ∫ x, F (x + L z) ∂μ) t (Fin.tail v)) =
        fun t => ∫ x, V t x ∂μ := funext fun t => ih t (Fin.tail v)
    rw [hv, hFdiff.fderiv, ContinuousLinearMap.integral_apply hDi]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have hf := (hF.contDiff.differentiable_iteratedFDeriv (m := k)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (x + L z)
    change D z x (v 0) = iteratedFDeriv ℝ (k + 1) F (x + L z) (fun i => L (v i))
    rw [hf.iteratedFDeriv_succ_apply_left']
    rfl

end Phi44.Proofs
