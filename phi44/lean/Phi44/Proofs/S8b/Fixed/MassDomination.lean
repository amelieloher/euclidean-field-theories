module

public import Phi44.Proofs.S8b.Fixed.ParameterStep
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S7b.Shift.ModeExistence
import Phi44.Proofs.S8a.StepA.JetGrowth
import Mathlib.Analysis.Calculus.MeanValue

/-! Local domination for differentiating a conditional density twice
in the bare mass, used at paper line 2413. -/

open Filter MeasureTheory Set Finset
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.Fixed

/-- A parameter derivative retains joint smoothness on the mass and field. -/
public theorem mass_derivative_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X → ℝ} (h : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun p : ℝ × X => deriv (fun l => F l p.2) p.1) := by
  have he (p : ℝ × X) : deriv (fun l => F l p.2) p.1 =
      fderiv ℝ (Function.uncurry F) p (1, 0) := by
    have hc : HasDerivAt (fun l => (l, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((h.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hc).deriv
  simp only [he]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem abs_le_of_first_jet {N : ℕ} [NeZero N]
    {f : TorusField N → ℝ} {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hf : Differentiable ℝ f) (h₁ : DerivBound r 1 f B) (φ : TorusField N) :
    |f φ| ≤ (|f 0| + Fintype.card (TorusSite N) * B * (Fintype.card (TorusSite N) : ℝ) ^ 2) *
      Real.exp (2 * ‖φ‖) := by
  let C := (Fintype.card (TorusSite N) : ℝ) * B * (Fintype.card (TorusSite N) : ℝ) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd (x : TorusField N) : ‖fderiv ℝ f x‖ ≤ C * Real.exp ‖x‖ := by
    have hh := stepA_derivBound_norm hr hB h₁ x
    rw [norm_iteratedFDeriv_one] at hh
    simpa [C, Fintype.card_fun, mul_assoc] using hh
  have hsub : ‖f φ - f 0‖ ≤ (C * Real.exp ‖φ‖) * ‖φ‖ := by
    have h₀ : (0 : TorusField N) ∈ Metric.closedBall 0 ‖φ‖ := by simp
    have hφ : φ ∈ Metric.closedBall (0 : TorusField N) ‖φ‖ := by simp
    simpa only [sub_zero] using (convex_closedBall (0 : TorusField N) ‖φ‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => (hd x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)) hC)) h₀ hφ
  have hnorm : ‖φ‖ ≤ Real.exp ‖φ‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [← Real.norm_eq_abs]
  calc
    ‖f φ‖ ≤ ‖f φ - f 0‖ + |f 0| := by
      rw [← Real.norm_eq_abs (f 0)]
      exact norm_le_norm_sub_add _ _
    _ ≤ C * Real.exp ‖φ‖ * Real.exp ‖φ‖ + |f 0| :=
      add_le_add (hsub.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))) le_rfl
    _ ≤ _ := by
      change C * Real.exp ‖φ‖ * Real.exp ‖φ‖ + |f 0| ≤ (|f 0| + C) * Real.exp (2 * ‖φ‖)
      rw [two_mul, Real.exp_add, mul_assoc, add_mul, add_comm (|f 0| * _)]
      have he := Real.one_le_exp (norm_nonneg φ)
      exact add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _)
        (one_le_mul_of_one_le_of_one_le he he))

private theorem conditional_smooth {b N : ℕ} [NeZero b] [NeZero N]
    {H : ℝ → TorusField (b * N) → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (ψ : TorusField N) :
    ContDiff ℝ ∞ (fun p : ℝ × TorusField (b * N) => conditionalPotential b (H p.1) ψ p.2) := by
  unfold conditionalPotential
  apply hH.add
  unfold Matrix.mulVec dotProduct
  fun_prop

/-- Uniform local first-jet bounds together with conditional coercivity
give the domination needed for the second derivative identity. -/
public theorem mass_step_domination {b N : ℕ} [NeZero b] [NeZero N] {U : Set ℝ}
    {H D₁ D₂ : ℝ → TorusField (b * N) → ℝ}
    (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (hD₁ : ContDiff ℝ ∞ (Function.uncurry D₁))
    (hD₂ : ContDiff ℝ ∞ (Function.uncurry D₂))
    {c r B₁ B₂ : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h₁ : ∀ l ∈ U, DerivBound r 1 (D₁ l) B₁) (h₂ : ∀ l ∈ U, DerivBound r 1 (D₂ l) B₂)
    (ψ : TorusField N) (hco : ∀ l ∈ U, HessianGE c (conditionalPotential b (H l) ψ))
    (l : ℝ) :
    ∃ ε > 0, ∃ G : TorusField (b * N) → ℝ, Integrable G ∧
      ∀ u ∈ U, |u - l| < ε → ∀ φ,
      Real.exp (-conditionalPotential b (H u) ψ φ) *
        ((1 + |D₁ u φ|) * (1 + |D₁ u φ|) + |D₂ u φ|) ≤ G φ := by
  let W (u : ℝ) := conditionalPotential b (H u) ψ
  have hw : ContDiff ℝ ∞ (Function.uncurry W) := conditional_smooth hH ψ
  let J : TorusField (b * N) →L[ℝ] (ℝ × TorusField (b * N)) :=
    (ContinuousLinearMap.inr ℝ ℝ (TorusField (b * N)))
  have he (u : ℝ) : fderiv ℝ (W u) 0 = (fderiv ℝ (Function.uncurry W) (u, 0)).comp J := by
    have hp : HasFDerivAt (fun x : TorusField (b * N) => (u, x)) J 0 := by
      simpa only [J, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
        (J.hasFDerivAt (x := 0)).const_add (u, 0)
    exact ((hw.differentiable (by simp) (u, 0)).hasFDerivAt.comp 0 hp).fderiv
  have hgrad : Continuous (fun u => ‖fderiv ℝ (W u) 0‖) := by
    simp_rw [he]
    have h := (hw.fderiv_right (m := ∞) (by simp)).continuous.comp
      (show Continuous (fun u : ℝ => (u, (0 : TorusField (b * N)))) from
        continuous_id.prodMk continuous_const)
    exact (h.clm_comp continuous_const).norm
  have h0 : Continuous (fun u => |W u 0|) :=
    (hw.continuous.comp (continuous_id.prodMk continuous_const)).abs
  have h01 : Continuous (fun u => |D₁ u 0|) :=
    (hD₁.continuous.comp (continuous_id.prodMk continuous_const)).abs
  have h02 : Continuous (fun u => |D₂ u 0|) :=
    (hD₂.continuous.comp (continuous_id.prodMk continuous_const)).abs
  let C := |W l 0| + 1
  let D := ‖fderiv ℝ (W l) 0‖ + 1
  let L₁ := |D₁ l 0| + 1
  let L₂ := |D₂ l 0| + 1
  have hnear : ∀ᶠ u in 𝓝 l, |W u 0| < C ∧ ‖fderiv ℝ (W u) 0‖ < D ∧
      |D₁ u 0| < L₁ ∧ |D₂ u 0| < L₂ :=
    (h0.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).and
      ((hgrad.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).and
        ((h01.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).and
          (h02.continuousAt.eventually_lt continuousAt_const (lt_add_one _))))
  obtain ⟨ε, hε, hnear'⟩ := Metric.eventually_nhds_iff.mp hnear
  let I := {u ∈ U | |u - l| < ε}
  have hnearI (u : ℝ) (hu : u ∈ I) := hnear' (by simpa only [Real.dist_eq] using hu.2)
  have hlower (u : ℝ) (hu : u ∈ I) (φ : TorusField (b * N)) :
      c / 4 * (∑ x, φ x ^ 2) - (C + D ^ 2 / c) ≤ W u φ := by
    have hs : ContDiff ℝ 2 (W u) :=
      (hw.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have htan := shift_tangent_lower hs (hco u hu.1) φ
    have hbound := (fderiv ℝ (W u) 0).le_opNorm φ
    rw [Real.norm_eq_abs] at hbound
    have hl := (neg_abs_le _).trans' (neg_le_neg
      (hbound.trans (mul_le_mul_of_nonneg_right (hnearI u hu).2.1.le (norm_nonneg _))))
    have hnorm : ‖φ‖ ^ 2 ≤ ∑ x, φ x ^ 2 := by
      have hpos : 0 ≤ ∑ x, φ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h' : ‖φ‖ ≤ √(∑ x, φ x ^ 2) := by
        apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
        intro x
        rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hpos, sq_abs]
        exact single_le_sum (f := fun x => φ x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (Real.sq_sqrt hpos)
    have hYoung : D * ‖φ‖ - c / 4 * ‖φ‖ ^ 2 ≤ D ^ 2 / c := by
      apply (le_div_iff₀ hc).2
      nlinarith only [sq_nonneg (c * ‖φ‖ / 2 - D)]
    have hC : -C ≤ W u 0 := (neg_le_neg (hnearI u hu).1.le).trans (neg_abs_le _)
    linarith only [htan, hC, hl, hYoung, mul_le_mul_of_nonneg_left hnorm (show 0 ≤ c / 4 by positivity)]
  let n : ℝ := Fintype.card (TorusSite (b * N))
  let K := max (L₁ + n * B₁ * n ^ 2) (L₂ + n * B₂ * n ^ 2)
  have hK : 0 ≤ K := (show 0 ≤ L₁ + n * B₁ * n ^ 2 by dsimp [L₁, n]; positivity).trans
    (le_max_left _ _)
  have hdiff₁ (u : ℝ) : Differentiable ℝ (D₁ u) :=
    (hD₁.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hdiff₂ (u : ℝ) : Differentiable ℝ (D₂ u) :=
    (hD₂.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  obtain ⟨G, hG, hG'⟩ := parameter_majorant_of_quadratic (V := W) (H₁ := D₁) (H₂ := D₂)
    (U := I) (by positivity : 0 < c / 4) (by norm_num : (0 : ℝ) ≤ 2) hK hlower
    (fun u hu φ => (abs_le_of_first_jet hr hB₁ (hdiff₁ u) (h₁ u hu.1) φ).trans
      (mul_le_mul_of_nonneg_right ((add_le_add (hnearI u hu).2.2.1.le le_rfl).trans
        (le_max_left _ _)) (Real.exp_nonneg _)))
    (fun u hu φ => (abs_le_of_first_jet hr hB₂ (hdiff₂ u) (h₂ u hu.1) φ).trans
      (mul_le_mul_of_nonneg_right ((add_le_add (hnearI u hu).2.2.2.le le_rfl).trans
        (le_max_right _ _)) (Real.exp_nonneg _)))
  exact ⟨ε, hε, G, hG, fun u hu he φ => hG' u ⟨hu, he⟩ φ⟩

end Phi44.Proofs.Fixed
