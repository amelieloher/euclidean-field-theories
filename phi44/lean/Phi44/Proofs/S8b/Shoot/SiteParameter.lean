module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Field and bare mass derivatives of the posterior cumulants in
paper lines 2280–2289. -/

namespace Phi44.Proofs

open Filter Finset MeasureTheory
open scoped Topology

private theorem abs_pow_gaussian_integrable (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-(x ^ 2))) := by
  have hn : (-1 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
  have hi := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num) hn
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, Real.rpow_natCast,
    abs_of_pos (Real.exp_pos _), neg_one_mul] using hi.norm

private theorem shooting_site_parameter_deriv (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {U : Set ℝ} (hU : Convex ℝ U) {t : ℝ} (ht : t ∈ U)
    (V : ℝ → ℝ → ℝ) (hV : ∀ s, Measurable (V s))
    (p : ℕ) (a : ℝ)
    (hD : ∀ x, ∀ s ∈ U, HasDerivWithinAt (fun r => V r x) (a * x ^ p) U s)
    {ε D : ℝ} (hε : 0 < ε)
    (hdom : ∀ s ∈ U, |s - t| < ε → ∀ x, -V s x ≤ D - x ^ 2)
    {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℝ) (d : Fin l → ℕ) :
    let P (s : ℝ) := (volume : Measure ℝ).tilted (fun x => -V s x)
    let F (i : Fin l) (x : ℝ) := c i * x ^ d i
    HasJointMoments (P t) (Fin.cons (fun x => a * x ^ p) F) ∧
    HasDerivWithinAt (fun s => jointCumulant (P s) F)
      (-jointCumulant (P t) (Fin.cons (fun x => a * x ^ p) F)) U t := by
  intro P F
  let W (_ x : ℝ) := a * x ^ p
  have hW (s : ℝ) : Measurable (W s) := by dsimp [W]; fun_prop
  have hF (i : Fin l) : Measurable (F i) := by dsimp [F]; fun_prop
  have hmajor : ∃ ε > 0, ∀ B : Finset (Fin l), ∃ G : ℝ → ℝ, Integrable G ∧
      ∀ s ∈ U, |s - t| < ε → ∀ x,
        Real.exp (-V s x) * (1 + |W s x|) * ∏ i ∈ B, |F i x| ≤ G x := by
    refine ⟨ε, hε, fun B => ?_⟩
    let n := ∑ i ∈ B, d i
    let C := ∏ i ∈ B, |c i|
    refine ⟨fun x => (Real.exp D * C) *
      (|x| ^ n * Real.exp (-(x ^ 2)) + |a| * (|x| ^ (n + p) * Real.exp (-(x ^ 2)))),
      ((abs_pow_gaussian_integrable n).add
        ((abs_pow_gaussian_integrable (n + p)).const_mul |a|)).const_mul _,
      fun s hs hst x => ?_⟩
    have hexp : Real.exp (-V s x) ≤ Real.exp D * Real.exp (-(x ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      exact hdom s hs hst x
    have hpoly : ∏ i ∈ B, |F i x| = C * |x| ^ n := by
      simp only [F, abs_mul, abs_pow, C, n, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [hpoly]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp (by positivity)) (by positivity)).trans_eq ?_
    simp only [W, abs_mul, abs_pow, pow_add]
    ring
  have hv : (volume : Measure ℝ) ≠ 0 := MeasureTheory.Measure.measure_univ_ne_zero.mp (by simp)
  obtain ⟨_, _, hMom, hDer⟩ := h ℝ volume l V W F U t hl hv hU ht hV hW hF hD hmajor
  exact ⟨hMom, hDer⟩

private theorem shooting_site_field_density (mass g u : ℝ) :
    (volume : Measure ℝ).tilted (fun x => -((32 + mass / 2) * x ^ 2 + g / 4 * x ^ 4 - 64 * u * x)) =
      singleSiteFirstPosterior mass g u := by
  let f (x : ℝ) := -((32 + mass / 2) * x ^ 2 + g / 4 * x ^ 4 - 64 * u * x)
  have he (x : ℝ) : -32 * (x - u) ^ 2 - mass / 2 * x ^ 2 - g / 4 * x ^ 4 = f x + (-32 * u ^ 2) := by
    dsimp [f]
    ring
  change volume.tilted f = _
  unfold singleSiteFirstPosterior
  simp_rw [he, Measure.tilted, Real.exp_add]
  rw [integral_mul_const]
  congr 1
  funext x
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Differentiating a posterior cumulant in the observed field inserts
the spin multiplied by the coefficient of the field tilt. -/
public theorem shooting_site_field_cumulant_deriv (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass g u : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g)
    {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℝ) (d : Fin l → ℕ) :
    HasJointMoments (singleSiteFirstPosterior mass g u)
      (Fin.cons (fun x : ℝ => -64 * x) (fun i (x : ℝ) => c i * x ^ d i)) ∧
    HasDerivAt
      (fun s => jointCumulant (singleSiteFirstPosterior mass g s) (fun i (x : ℝ) => c i * x ^ d i))
      (-jointCumulant (singleSiteFirstPosterior mass g u)
        (Fin.cons (fun x : ℝ => -64 * x) (fun i (x : ℝ) => c i * x ^ d i))) u := by
  let V (s x : ℝ) := (32 + mass / 2) * x ^ 2 + g / 4 * x ^ 4 - 64 * s * x
  have hV (s : ℝ) : Measurable (V s) := by dsimp [V]; fun_prop
  have hD (x s : ℝ) (_ : s ∈ Set.univ) :
      HasDerivWithinAt (fun r => V r x) (-64 * x ^ 1) Set.univ s := by
    have hh := ((hasDerivAt_id s).const_mul 64).mul_const x
    have hh' := ((hasDerivAt_const s ((32 + mass / 2) * x ^ 2 + g / 4 * x ^ 4)).sub hh)
    change HasDerivWithinAt ((fun _ : ℝ => (32 + mass / 2) * x ^ 2 + g / 4 * x ^ 4) -
      fun r : ℝ => 64 * r * x) _ _ _
    simpa only [id_eq, mul_one, zero_sub, neg_mul, pow_one] using hh'.hasDerivWithinAt
  have hdom (s : ℝ) (_ : s ∈ Set.univ) (hst : |s - u| < 1) (x : ℝ) :
      -V s x ≤ (64 * (|u| + 1)) ^ 2 - x ^ 2 := by
    have hs : |s| ≤ |u| + 1 := by
      calc
        |s| = |(s - u) + u| := by rw [sub_add_cancel]
        _ ≤ |s - u| + |u| := abs_add_le ..
        _ ≤ |u| + 1 := by linarith only [hst]
    have hmass' := mul_nonneg (show 0 ≤ 1 + mass by linarith only [hmass]) (sq_nonneg x)
    have hlin : 64 * s * x ≤ (64 * (|u| + 1)) * |x| := by
      calc
        _ ≤ 64 * |s| * |x| := by
          simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 64 by norm_num)] using le_abs_self (64 * s * x)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (abs_nonneg _)
    have hsq := sq_nonneg (64 * (|u| + 1) - |x|)
    rw [sub_sq, sq_abs] at hsq
    dsimp [V]
    nlinarith only [hlin, hmass', hsq, sq_nonneg x, sq_nonneg (64 * (|u| + 1)),
      mul_nonneg hg (show 0 ≤ x ^ 4 by positivity)]
  have he (s : ℝ) : volume.tilted (fun x => -V s x) = singleSiteFirstPosterior mass g s :=
    shooting_site_field_density mass g s
  simpa only [he, pow_one, hasDerivWithinAt_univ] using
    (shooting_site_parameter_deriv h (convex_univ : Convex ℝ Set.univ) (Set.mem_univ u)
      V hV 1 (-64) hD one_pos hdom hl c d)

/-- Differentiating in the bare mass inserts the quadratic potential.
At the ends of the interval the formula is for the within derivative. -/
public theorem shooting_site_mass_cumulant_deriv (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass g u : ℝ} (hmass : mass ∈ Set.Icc (-1 : ℝ) 1) (hg : 0 ≤ g)
    {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℝ) (d : Fin l → ℕ) :
    HasJointMoments (singleSiteFirstPosterior mass g u)
      (Fin.cons (fun x : ℝ => (1 / 2) * x ^ 2) (fun i (x : ℝ) => c i * x ^ d i)) ∧
    HasDerivWithinAt
      (fun s => jointCumulant (singleSiteFirstPosterior s g u) (fun i (x : ℝ) => c i * x ^ d i))
      (-jointCumulant (singleSiteFirstPosterior mass g u)
        (Fin.cons (fun x : ℝ => (1 / 2) * x ^ 2) (fun i (x : ℝ) => c i * x ^ d i)))
      (Set.Icc (-1) 1) mass := by
  let V (s x : ℝ) := (32 * (x - u) ^ 2 + g / 4 * x ^ 4) + s * ((1 / 2) * x ^ 2)
  have hV (s : ℝ) : Measurable (V s) := by dsimp [V]; fun_prop
  have hD (x s : ℝ) (_ : s ∈ Set.Icc (-1 : ℝ) 1) :
      HasDerivWithinAt (fun r => V r x) ((1 / 2) * x ^ 2) (Set.Icc (-1) 1) s := by
    simpa only [V, id_eq, one_mul] using (((hasDerivAt_id s).mul_const ((1 / 2) * x ^ 2)).const_add
      (32 * (x - u) ^ 2 + g / 4 * x ^ 4)).hasDerivWithinAt
  have hdom (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (_ : |s - mass| < 1) (x : ℝ) :
      -V s x ≤ 32 * u ^ 2 - x ^ 2 := by
    have hmass' := mul_nonneg (show 0 ≤ 1 + s by linarith only [hs.1]) (sq_nonneg x)
    dsimp [V]
    nlinarith only [hmass', sq_nonneg (x - 2 * u), sq_nonneg x,
      mul_nonneg hg (show 0 ≤ x ^ 4 by positivity)]
  have he (s : ℝ) : volume.tilted (fun x => -V s x) = singleSiteFirstPosterior s g u := by
    unfold singleSiteFirstPosterior
    congr 1
    funext x
    dsimp [V]
    ring
  simpa only [he] using
    (shooting_site_parameter_deriv h (convex_Icc (-1) 1) hmass V hV 2 (1 / 2) hD
      one_pos hdom hl c d)

/-- Scaling individual factors scales the joint cumulant by the product
of their coefficients. Each index occurs in exactly one partition block. -/
public theorem shooting_cumulant_scale {l : ℕ} (μ : Measure ℝ) (F : Fin l → ℝ → ℝ)
    (a : Fin l → ℝ) :
    jointCumulant μ (fun i s => a i * F i s) = (∏ i, a i) * jointCumulant μ F := by
  classical
  unfold jointCumulant
  rw [mul_sum]
  apply sum_congr rfl
  intro π _
  simp_rw [prod_mul_distrib, integral_const_mul]
  rw [prod_mul_distrib]
  have hprod :
      (∏ P ∈ π.parts, ∏ i ∈ P, a i) = ∏ i, a i := by
    simpa only [id_eq, π.biUnion_parts] using (prod_biUnion (f := a) π.disjoint).symm
  rw [hprod]
  ring

end Phi44.Proofs
