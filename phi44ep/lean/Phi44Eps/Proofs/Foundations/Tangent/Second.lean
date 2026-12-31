module

public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation
import Phi44Eps.Proofs.Foundations.Tangent.Pair
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The second derivative of the solution in the initial value

Proof of `ForcedEquation.partSecondTangent.Stmt` from `pair_tangent`: the flow of the pair `(Φ(u₀,t), J(u₀,t) w)` is of class `C¹` in `(u₀,w)`, and the derivative of its second
component in the direction `(e,0)` at `w = 1_y` is the column `y` of `J₂(u₀,e,t)`.
-/

public section

open MeasureTheory Set Function
open scoped NNReal Matrix

namespace Phi44Eps.Proofs

open Tangent in
/-- **The second derivative of the solution in the initial value.** -/
theorem forcedEquationSecondTangent : Phi44Eps.ForcedEquation.partSecondTangent.Stmt := by
  intro X _ _ b hb hd hJb hJb' f _ Φ hΦ J hJ
  obtain ⟨G, hG, hGd, hGe⟩ := pair_tangent hb hd hJb hJb' hΦ hJ
  have hUJ : ∀ (t : ℝ≥0) v w, (pairFlow Φ J (v, w) t).2 = J v t *ᵥ w := fun t v w => by simp [pairFlow]
  have hcol : ∀ (M : Matrix X X ℝ) (x y : X), (M *ᵥ Pi.single y 1) x = M x y := fun M x y => by rw [Matrix.mulVec_single_one]; rfl
  refine ⟨fun t => ?_, fun u e t => Matrix.of fun x y => (G (u, Pi.single y 1) t (e, 0)).2 x, ?_, fun u e t x y => ?_, fun u e t x y => ?_⟩
  · -- two derivatives
    have hU1 : ContDiff ℝ 1 fun p => pairFlow Φ J p t :=
      contDiff_one_iff_hasFDerivAt.2 ⟨fun p => G p t, hG.comp (continuous_id.prodMk continuous_const), fun p => hGd p t t.2⟩
    have h1 : ContDiff ℝ 1 fun v => (Matrix.toLin' (J v t)).toContinuousLinearMap := by
      refine contDiff_clm_apply_iff.2 fun w => ?_
      have h2 : ContDiff ℝ 1 fun v : X → ℝ => (pairFlow Φ J (v, w) t).2 := contDiff_snd.comp (hU1.comp (contDiff_id.prodMk contDiff_const))
      simp only [hUJ] at h2
      exact h2
    exact (contDiff_succ_iff_hasFDerivAt (n := 1)).2 ⟨_, h1, fun v => hJ v t⟩
  · refine continuous_pi fun x => continuous_pi fun y => (continuous_apply x).comp (continuous_snd.comp ?_)
    have h1 : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => ((p.1, (Pi.single y 1 : X → ℝ)), (p.2.2 : ℝ)) := by fun_prop
    have h2 : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => (p.2.1, (0 : X → ℝ)) := by fun_prop
    exact (hG.comp h1).clm_apply h2
  · -- the derivative in a direction
    have h1 : HasFDerivAt (fun v : X → ℝ => (v, (Pi.single y 1 : X → ℝ))) (ContinuousLinearMap.inl ℝ (X → ℝ) (X → ℝ)) u := hasFDerivAt_prodMk_left u _
    have h2 := (hasFDerivAt_pi'.1 ((hGd (u, Pi.single y 1) t t.2).comp u h1).snd) x
    have h3 : (fun v => J v t x y) = fun v => (pairFlow Φ J (v, Pi.single y 1) t).2 x := by
      funext v
      rw [hUJ, hcol]
    rw [h3]
    exact h2.hasLineDerivAt e
  · -- the equation
    beta_reduce
    rw [Matrix.of_apply, hGe _ t t.2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    simp only [Finset.sum_add_distrib, Matrix.mul_apply, Matrix.of_apply, Real.coe_toNNReal s hs.1, hcol, mul_comm (J u s.toNNReal _ y)]

end Phi44Eps.Proofs
