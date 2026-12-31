module

public import Phi44.Defs.S8a.Growth
public import Phi44.Proofs.S7b.Calc.Parameter
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential growth and differentiation under a Gaussian translation

The covariance stays fixed in paper line 1894. An exponential moment of that
fixed Gaussian controls the derivatives of the translated integrand.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Every evaluated derivative through the prescribed order has exponential growth. -/
public theorem interp_evaluated_growth {k j : ℕ} {F : (X → ℝ) → ℝ}
    (hF : ContDiff ℝ k F ∧ ∀ l ≤ k, ∃ C a : ℝ, ∀ x, ‖iteratedFDeriv ℝ l F x‖ ≤ C * Real.exp (a * ‖x‖))
    (hj : j ≤ k) (v : Fin j → X → ℝ) :
    HasExpGrowth (fun x => iteratedFDeriv ℝ j F x v) := by
  obtain ⟨C, a, h⟩ := hF.2 j hj
  let P := ∏ i, ‖v i‖
  refine ⟨(ContinuousMultilinearMap.apply ℝ _ ℝ v).continuous.comp
    (hF.1.continuous_iteratedFDeriv (by exact_mod_cast hj)), C * P, a, fun x => ?_⟩
  rw [← Real.norm_eq_abs, mul_right_comm C]
  exact ((iteratedFDeriv ℝ j F x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h x) (prod_nonneg fun _ _ => norm_nonneg _))

/-- The order zero case of the growth condition. -/
public theorem interp_function_growth {k : ℕ} {F : (X → ℝ) → ℝ}
    (hF : ContDiff ℝ k F ∧ ∀ l ≤ k, ∃ C a : ℝ, ∀ x, ‖iteratedFDeriv ℝ l F x‖ ≤ C * Real.exp (a * ‖x‖)) :
    HasExpGrowth F := by
  simpa only [iteratedFDeriv_zero_apply] using interp_evaluated_growth hF (Nat.zero_le k) Fin.elim0

private theorem norm_exp_sum [Nonempty X] (x : X → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (a * ‖x‖) ≤ ∑ j, (Real.exp (a * x j) + Real.exp (-a * x j)) := by
  classical
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => ‖x j‖) univ_nonempty
  have hn := (pi_norm_le_iff_of_nonneg (norm_nonneg (x i))).mpr (fun j => hi j (mem_univ j))
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ha)).trans ?_
  refine le_trans ?_ (single_le_sum (f := fun j => Real.exp (a * x j) + Real.exp (-a * x j))
    (fun _ _ => by positivity) (mem_univ i))
  rw [Real.norm_eq_abs]
  rcases le_total 0 (x i) with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- Exponential moments of a Gaussian on finite field coordinates. -/
public theorem interp_gaussian_exp_norm [DecidableEq X] [Nonempty X]
    {S : Matrix X X ℝ} (hS : S.PosSemidef) (a : ℝ) :
    Integrable (fun x : X → ℝ => Real.exp (a * ‖x‖))
      ((multivariateGaussian (0 : EuclideanSpace ℝ X) S).map WithLp.ofLp) := by
  let γ := (multivariateGaussian (0 : EuclideanSpace ℝ X) S).map WithLp.ofLp
  let A := max a 0
  have hcoord (i : X) (c : ℝ) : Integrable (fun x : X → ℝ => Real.exp (c * x i)) γ := by
    have hm : γ.map (fun x : X → ℝ => x i) = gaussianReal 0 (S i i).toNNReal := by
      rw [show γ = _ from rfl, Measure.map_map (measurable_pi_apply i)
        (PiLp.continuous_ofLp 2 (fun _ : X => ℝ)).measurable]
      simpa only [PiLp.zero_apply, Function.comp_def] using
        (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ X)) hS (i := i)).map_eq
    apply (integrable_map_measure (g := fun z : ℝ => Real.exp (c * z))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp
    rw [hm]
    exact integrable_exp_mul_gaussianReal c
  apply (integrable_finsetSum univ (fun i _ => (hcoord i A).add (hcoord i (-A)))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖Real.exp (a * ‖x‖)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  simpa only [_root_.sum_apply, Pi.add_apply] using
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a 0) (norm_nonneg x))).trans
      (norm_exp_sum x (le_max_right a 0))

private theorem shift_dom {L : (Y → ℝ) →L[ℝ] (X → ℝ)} {z t : Y → ℝ}
    (ht : t ∈ Metric.ball z 1) (x : X → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (a * ‖x + L t‖) ≤ Real.exp (a * (‖L‖ * (‖z‖ + 1))) * Real.exp (a * ‖x‖) := by
  have htz : ‖t - z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
  have htn : ‖t‖ ≤ ‖z‖ + 1 := by linarith only [norm_le_norm_sub_add t z, htz]
  have hlin := (L.le_opNorm t).trans (mul_le_mul_of_nonneg_left htn (norm_nonneg L))
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (by linarith only [hlin])) ha)

/-- For a fixed measure with exponential moments, the known smooth expectation
has the differentiated integrand as its derivative at each admissible order. -/
public theorem interp_shift_derivative {μ : Measure (X → ℝ)}
    (hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    (L : (Y → ℝ) →L[ℝ] (X → ℝ)) {F : (X → ℝ) → ℝ} {k : ℕ}
    (hF : ContDiff ℝ k F ∧ ∀ l ≤ k, ∃ C a : ℝ, ∀ x, ‖iteratedFDeriv ℝ l F x‖ ≤ C * Real.exp (a * ‖x‖))
    (hs : ContDiff ℝ ∞ (fun z : Y → ℝ => ∫ x, F (x + L z) ∂μ))
    {j : ℕ} (hj : j ≤ k) (z : Y → ℝ) (v : Fin j → Y → ℝ) :
    iteratedFDeriv ℝ j (fun z : Y → ℝ => ∫ x, F (x + L z) ∂μ) z v =
      ∫ x, iteratedFDeriv ℝ j F (x + L z) (fun i => L (v i)) ∂μ := by
  induction j generalizing z with
  | zero => simp only [iteratedFDeriv_zero_apply]
  | succ j ih =>
    let w : Fin j → X → ℝ := fun i => L (v i.succ)
    let f (x : X → ℝ) := iteratedFDeriv ℝ j F x w
    let V (t : Y → ℝ) (x : X → ℝ) := f (x + L t)
    let D (t : Y → ℝ) (x : X → ℝ) := (fderiv ℝ f (x + L t)).comp L
    have hlt : (j : ℕ∞ω) < k := by exact_mod_cast (show j < k by omega)
    have hjk : 1 + j ≤ k := by omega
    have hf : ContDiff ℝ 1 f :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ w).contDiff.comp
        (hF.1.iteratedFDeriv_right (by exact_mod_cast hjk))
    have hD (t : Y → ℝ) (x : X → ℝ) : HasFDerivAt (fun y => V y x) (D t x) t :=
      ((hf.differentiable (by simp) _).hasFDerivAt).comp t (L.hasFDerivAt.const_add x)
    have hDc (t : Y → ℝ) : Continuous (D t) := by
      have ha : Continuous (fun x => fderiv ℝ f (x + L t)) :=
        (hf.continuous_fderiv (by simp)).comp (continuous_id.add continuous_const)
      exact ((ContinuousLinearMap.compL ℝ _ _ _).flip L).continuous.comp ha
    have he (t : Y → ℝ) (x : X → ℝ) (u : Y → ℝ) :
        D t x u = iteratedFDeriv ℝ (j + 1) F (x + L t) (Fin.cons (L u) w) := by
      unfold D f
      rw [(hF.1.differentiable_iteratedFDeriv hlt _).iteratedFDeriv_succ_apply_left']
      rfl
    obtain ⟨B, a, hB⟩ := hF.2 (j + 1) hj
    have hB₀ : 0 ≤ B := by simpa only [norm_zero, mul_zero, Real.exp_zero, mul_one] using
      (norm_nonneg _).trans (hB 0)
    let A := max a 0
    let C := B * (∏ i, ‖w i‖) * ‖L‖
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB₀ (prod_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)
    have hb (t : Y → ℝ) (x : X → ℝ) : ‖D t x‖ ≤ C * Real.exp (A * ‖x + L t‖) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (Real.exp_nonneg _))
      intro u
      rw [he]
      calc
        _ ≤ ‖iteratedFDeriv ℝ (j + 1) F (x + L t)‖ * (‖L u‖ * ∏ i, ‖w i‖) := by
          simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using
            (iteratedFDeriv ℝ (j + 1) F (x + L t)).le_opNorm (Fin.cons (L u) w)
        _ ≤ (B * Real.exp (A * ‖x + L t‖)) * ((‖L‖ * ‖u‖) * ∏ i, ‖w i‖) :=
          mul_le_mul ((hB _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (le_max_left a 0) (norm_nonneg _))) hB₀))
            (mul_le_mul_of_nonneg_right (L.le_opNorm u) (prod_nonneg fun _ _ => norm_nonneg _))
            (by positivity) (by positivity)
        _ = _ := by dsimp only [C]; ring
    let bound (x : X → ℝ) := (C * Real.exp (A * (‖L‖ * (‖z‖ + 1)))) * Real.exp (A * ‖x‖)
    have hbound : Integrable bound μ := (hm A).const_mul _
    have hdom (x : X → ℝ) (t : Y → ℝ) (ht : t ∈ Metric.ball z 1) : ‖D t x‖ ≤ bound x := by
      rw [show bound x = C * (Real.exp (A * (‖L‖ * (‖z‖ + 1))) * Real.exp (A * ‖x‖)) by
        dsimp only [bound]; ring]
      exact (hb t x).trans (mul_le_mul_of_nonneg_left (shift_dom ht x (le_max_right a 0)) hC)
    have hVi : Integrable (V z) μ := by
      apply calcExpGrowth_integrable hm
      obtain ⟨hcont, B', a', hg⟩ := interp_evaluated_growth hF (by omega : j ≤ k) w
      have hB' : 0 ≤ B' := by
        simpa only [norm_zero, mul_zero, Real.exp_zero, mul_one] using (abs_nonneg _).trans (hg 0)
      let a₀ := max a' 0
      refine ⟨hcont.comp (continuous_id.add continuous_const), B' * Real.exp (a₀ * ‖L z‖), a₀, fun x => ?_⟩
      rw [mul_assoc, ← Real.exp_add, ← mul_add]
      exact (hg _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_max_left a' 0) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (add_comm _ _)) (le_max_right a' 0)))) hB')
    have hDi : Integrable (D z) μ := hbound.mono' (hDc z).aestronglyMeasurable
      (Eventually.of_forall fun x => hdom x z (Metric.mem_ball_self zero_lt_one))
    have hdiff : HasFDerivAt (fun t => ∫ x, V t x ∂μ) (∫ x, D z x ∂μ) z :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (F := V)
        (Metric.ball_mem_nhds z zero_lt_one)
        (Eventually.of_forall fun t => (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
        hVi (hDc z).aestronglyMeasurable (Eventually.of_forall hdom) hbound
        (Eventually.of_forall fun x t _ => hD t x)
    rw [((hs.differentiable_iteratedFDeriv (m := j)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))) z).iteratedFDeriv_succ_apply_left']
    have hv : (fun t => iteratedFDeriv ℝ j (fun z => ∫ x, F (x + L z) ∂μ) t (Fin.tail v)) =
        fun t => ∫ x, V t x ∂μ := funext fun t => ih (by omega) t (Fin.tail v)
    rw [hv, hdiff.fderiv, ContinuousLinearMap.integral_apply hDi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change D z x (v 0) = _
    rw [he]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

end Phi44.Proofs
