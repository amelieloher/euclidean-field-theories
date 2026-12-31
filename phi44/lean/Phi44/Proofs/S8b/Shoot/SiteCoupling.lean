module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Differentiation in the coupling down to zero for the one-site posterior
in the shooting proof, paper lines 2280–2289. -/

namespace Phi44.Proofs

open Filter Finset MeasureTheory
open scoped Topology

private theorem abs_pow_gaussian_integrable (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-(x ^ 2))) := by
  have hn : (-1 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
  have hi := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num) hn
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, Real.rpow_natCast,
    abs_of_pos (Real.exp_pos _), neg_one_mul] using hi.norm

private theorem shooting_site_exponent_le {mass g : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g)
    (u x : ℝ) :
    -32 * (x - u) ^ 2 - mass / 2 * x ^ 2 - g / 4 * x ^ 4 ≤ 32 * u ^ 2 - x ^ 2 := by
  have hmass' := mul_nonneg (show 0 ≤ 1 + mass by linarith only [hmass]) (sq_nonneg x)
  nlinarith only [hmass', sq_nonneg (x - 2 * u), sq_nonneg x,
    mul_nonneg hg (show 0 ≤ x ^ 4 by positivity)]

/-- With monomial factors in the posterior, differentiation within the
nonnegative couplings inserts the quartic potential as a cumulant factor.
The domination used to instantiate the cumulant differentiation theorem
also applies at zero coupling. -/
public theorem shooting_site_coupling_deriv (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass g u : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g)
    {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℝ) (d : Fin l → ℕ) :
    HasJointMoments (singleSiteFirstPosterior mass g u)
      (Fin.cons (fun x : ℝ => x ^ 4 / 4) (fun i (x : ℝ) => c i * x ^ d i)) ∧
    HasDerivWithinAt
      (fun s => jointCumulant (singleSiteFirstPosterior mass s u) (fun i (x : ℝ) => c i * x ^ d i))
      (-jointCumulant (singleSiteFirstPosterior mass g u)
        (Fin.cons (fun x : ℝ => x ^ 4 / 4) (fun i (x : ℝ) => c i * x ^ d i)))
      (Set.Ici 0) g := by
  let V (s x : ℝ) := 32 * (x - u) ^ 2 + mass / 2 * x ^ 2 + s * (x ^ 4 / 4)
  let W (_ x : ℝ) := x ^ 4 / 4
  let F (i : Fin l) (x : ℝ) := c i * x ^ d i
  have hV (s : ℝ) : Measurable (V s) := by dsimp [V]; fun_prop
  have hW (s : ℝ) : Measurable (W s) := by dsimp [W]; fun_prop
  have hF (i : Fin l) : Measurable (F i) := by dsimp [F]; fun_prop
  have hD (x s : ℝ) (_ : s ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt (fun t => V t x) (W s x) (Set.Ici 0) s := by
    simpa only [V, W, id_eq, one_mul] using (((hasDerivAt_id s).mul_const (x ^ 4 / 4)).const_add
      (32 * (x - u) ^ 2 + mass / 2 * x ^ 2)).hasDerivWithinAt
  have hdom : ∃ ε > 0, ∀ P : Finset (Fin l), ∃ G : ℝ → ℝ, Integrable G ∧
      ∀ s ∈ Set.Ici (0 : ℝ), |s - g| < ε → ∀ x,
        Real.exp (-V s x) * (1 + |W s x|) * ∏ i ∈ P, |F i x| ≤ G x := by
    refine ⟨1, one_pos, fun P => ?_⟩
    let n := ∑ i ∈ P, d i
    let C := ∏ i ∈ P, |c i|
    refine ⟨fun x => (Real.exp (32 * u ^ 2) * C) *
      (|x| ^ n * Real.exp (-(x ^ 2)) + |x| ^ (n + 4) * Real.exp (-(x ^ 2))),
      ((abs_pow_gaussian_integrable n).add (abs_pow_gaussian_integrable (n + 4))).const_mul _,
      fun s hs _ x => ?_⟩
    have hexp : Real.exp (-V s x) ≤ Real.exp (32 * u ^ 2) * Real.exp (-(x ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h := shooting_site_exponent_le hmass hs u x
      dsimp only [V]
      linarith only [h]
    have hpoly : ∏ i ∈ P, |F i x| = C * |x| ^ n := by
      simp only [F, abs_mul, abs_pow, C, n, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [hpoly]
    have hW' : |W s x| ≤ |x| ^ 4 := by
      rw [show W s x = x ^ 4 / 4 from rfl, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow]
      exact div_le_self (by positivity) (by norm_num)
    calc
      _ ≤ (Real.exp (32 * u ^ 2) * Real.exp (-(x ^ 2))) * (1 + |x| ^ 4) * (C * |x| ^ n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hexp (add_le_add_right hW' 1) (by positivity) (by positivity)) (by positivity)
      _ = _ := by simp only [pow_add]; ring
  have hpost (s : ℝ) : (volume : Measure ℝ).tilted (fun x => -V s x) =
      singleSiteFirstPosterior mass s u := by
    unfold singleSiteFirstPosterior
    congr 1
    funext x
    dsimp only [V]
    ring
  have hv : (volume : Measure ℝ) ≠ 0 := MeasureTheory.Measure.measure_univ_ne_zero.mp (by simp)
  obtain ⟨_, _, hMom, hDer⟩ :=
    h ℝ volume l V W F (Set.Ici 0) g hl hv (convex_Ici 0) hg hV hW hF hD hdom
  simpa only [hpost, W, F] using And.intro hMom hDer

end Phi44.Proofs
