module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The variation of constants for a linear equation with a continuous forcing

If `y(r) = y(s) - ∫ₛʳ S y + g(r)`, then `y(t) = e^{-(t-s)S} y(s) + g(t) - ∫ₛᵗ e^{-(t-u)S} S g(u) du`. No derivative of the forcing `g` occurs, so the formula holds for every path of the noise
(paper `paper/phi44eps.tex`, lines 8353, 8403).
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Phi44Eps.Proofs.OrnsteinUhlenbeck

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem hasDerivAt_exp_entry (S : Matrix X X ℝ) (t u : ℝ) (x y : X) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (-(t - u) • S) x y) ((NormedSpace.exp (-(t - u) • S) * S) x y) u := by
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedAlgebra
  have h1 : HasDerivAt (fun u : ℝ => -(t - u)) 1 u := by
    simpa only [neg_sub, id_eq] using (hasDerivAt_id u).sub_const t
  have h2 := (hasDerivAt_exp_smul_const S (-(t - u))).scomp u h1
  rw [one_smul] at h2
  let L : Matrix X X ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)
  exact L.hasFDerivAt.comp_hasDerivAt u h2

theorem continuous_exp_entry (S : Matrix X X ℝ) (t : ℝ) (x y : X) : Continuous fun u : ℝ => NormedSpace.exp (-(t - u) • S) x y :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_exp_entry S t u x y).continuousAt

/-- **Variation of constants**, for the forcing `g(r) = y(r) - y(s) + ∫ₛʳ S y`. -/
theorem variation_of_constants (S : Matrix X X ℝ) {y g : ℝ → X → ℝ} (hy : Continuous y) (s t : ℝ)
    (hg : ∀ r x, g r x = y r x - y s x + ∫ u in s..r, (S *ᵥ y u) x) (x : X) :
    y t x = (NormedSpace.exp (-(t - s) • S) *ᵥ y s) x + (g t x - ∫ u in s..t, (NormedSpace.exp (-(t - u) • S) *ᵥ (S *ᵥ g u)) x) := by
  have hSy (z : X) : Continuous fun u => (S *ᵥ y u) z := (continuous_apply z).comp (Continuous.matrix_mulVec continuous_const hy)
  have hd (z : X) (r : ℝ) : HasDerivAt (fun r => y r z - g r z) (-(S *ᵥ y r) z) r := by
    have h : HasDerivAt (fun r => y s z - ∫ u in s..r, (S *ᵥ y u) z) (-(S *ᵥ y r) z) r :=
      ((hSy z).integral_hasStrictDerivAt s r).hasDerivAt.const_sub _
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [hg]
    ring
  have hgc : Continuous g := by
    refine continuous_pi fun z => ?_
    have h1 : Continuous fun r => y r z - g r z := continuous_iff_continuousAt.2 fun r => (hd z r).continuousAt
    refine (((continuous_apply z).comp hy).sub h1).congr fun r => ?_
    simp only [Pi.sub_apply, Function.comp_apply, sub_sub_cancel]
  have hEc : Continuous fun u : ℝ => NormedSpace.exp (-(t - u) • S) := continuous_matrix fun i j => continuous_exp_entry S t i j
  have hmain (u : ℝ) : HasDerivAt (fun u => (NormedSpace.exp (-(t - u) • S) *ᵥ (y u - g u)) x) (-(NormedSpace.exp (-(t - u) • S) *ᵥ (S *ᵥ g u)) x) u := by
    have h : HasDerivAt (fun u => ∑ z, NormedSpace.exp (-(t - u) • S) x z * (y u z - g u z))
        (∑ z, ((NormedSpace.exp (-(t - u) • S) * S) x z * (y u z - g u z) + NormedSpace.exp (-(t - u) • S) x z * -(S *ᵥ y u) z)) u :=
      HasDerivAt.fun_sum fun z _ => (hasDerivAt_exp_entry S t u x z).mul (hd z u)
    have e : ∑ z, ((NormedSpace.exp (-(t - u) • S) * S) x z * (y u z - g u z) + NormedSpace.exp (-(t - u) • S) x z * -(S *ᵥ y u) z) =
        ((NormedSpace.exp (-(t - u) • S) * S) *ᵥ (y u - g u)) x + (NormedSpace.exp (-(t - u) • S) *ᵥ -(S *ᵥ y u)) x := by
      rw [Finset.sum_add_distrib]
      rfl
    refine h.congr_deriv (e.trans ?_)
    have e' : NormedSpace.exp (-(t - u) • S) *ᵥ (S *ᵥ (y u - g u)) + NormedSpace.exp (-(t - u) • S) *ᵥ -(S *ᵥ y u) = -(NormedSpace.exp (-(t - u) • S) *ᵥ (S *ᵥ g u)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_neg]
      abel
    rw [← Matrix.mulVec_mulVec]
    exact congrFun e' x
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t) (fun u _ => hmain u)
    ((((continuous_apply x).comp (Continuous.matrix_mulVec hEc (Continuous.matrix_mulVec continuous_const hgc))).neg).intervalIntegrable _ _)
  have hgs : g s = 0 := funext fun z => by simp [hg]
  rw [intervalIntegral.integral_neg, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, hgs, sub_zero, Pi.sub_apply] at hint
  linarith

end Phi44Eps.Proofs.OrnsteinUhlenbeck
