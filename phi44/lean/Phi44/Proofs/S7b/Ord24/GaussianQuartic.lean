module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7b.Ord24.GaussianContraction
import Phi44.Proofs.S7b.Ord24.QuarticAverage
import Mathlib.Tactic.Ring

/-!
# Leading Gaussian quartic and its averaging error

The order-four Gaussian term is the transported quartic jet plus the
error from averaging the fine tensor (paper lines 1493–1497).
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- At the zero coarse field, the Gaussian contraction differs from
contraction of the fourth derivative at zero by a smaller tensor. -/
public theorem gaussianQuarticError
    (hcoarse : JointCumulant.DerivCoarse.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    {V F : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hGE : ∀ z', HessianGE c (conditionalPotential b V z'))
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hLaw : ∀ z', conditionalLaw b V z' =
      (multivariateGaussian (WithLp.toLp 2 (J *ᵥ z')) S).map WithLp.ofLp)
    (hF : HasBoundedHigherDerivs F)
    {r a B Q : ℝ} (hr : 0 < r) (ha : 0 < a) (hB : 0 < B)
    {w : TorusField (b * N)} (hw : ∀ x, 0 ≤ w x)
    (h₅ : ∀ z ys, |derivEntry 5 F z ys| ≤ a * envGrowth r w ys z)
    (hm : ∀ x, Integrable (fun z => Real.exp (2 * |z x|)) (conditionalLaw b V 0) ∧
      (∫ z, Real.exp (2 * |z x|) ∂conditionalLaw b V 0) ≤ B)
    (ys : Fin 4 → TorusSite N)
    (hcontract : ∀ T : (Fin 4 → TorusSite (b * N)) → ℝ,
      (∀ xs, |T xs| ≤ env r w xs) → |contract (fun _ => J) T ys| ≤ Q) :
    |jointCumulant (conditionalLaw b V 0)
      (Fin.append (fun _ : Fin 1 => F) (fun i z => (blockAvg b N *ᵥ z) (ys i))) -
      contract (fun _ => J) (derivEntry 4 F 0) ys| ≤
      (2 * B * (convexExpMass r) ^ 2) * a * Q := by
  let μ := conditionalLaw b V 0
  let E := fun xs => (∫ z, derivEntry 4 F z xs ∂μ) - derivEntry 4 F 0 xs
  let D := (2 * B * (convexExpMass r) ^ 2) * a
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (conditionalLaw b V 0)
    rw [hLaw]
    infer_instance
  have hmass : 0 < convexExpMass r := by
    have H := convex_sum_exp r hr (0 : TorusSite (b * N))
    exact (sum_pos (fun _ _ => Real.exp_pos _) (univ_nonempty)).trans_le H
  have hD : 0 < D := by unfold D; positivity
  have hE (xs : Fin 4 → TorusSite (b * N)) : |E xs| ≤ D * env r w xs :=
    quarticAverage hF hr ha.le hw h₅ hm xs
  have he := hcontract (fun xs => E xs / D) fun xs => by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, mul_comm]
    exact hE xs
  have hscale : contract (fun _ => J) (fun xs => E xs / D) ys =
      contract (fun _ => J) E ys / D := by
    unfold contract
    rw [sum_div]
    exact sum_congr rfl fun xs _ => div_mul_eq_mul_div _ _ _
  rw [hscale, abs_div, abs_of_pos hD, div_le_iff₀ hD, mul_comm Q D] at he
  rw [gaussianContraction hcoarse hexp hV hc hGE S J hLaw hF (by decide : 2 ≤ 4)]
  have heq : contract (fun _ => J) (fun xs => ∫ z, derivEntry 4 F z xs ∂μ) ys -
      contract (fun _ => J) (derivEntry 4 F 0) ys = contract (fun _ => J) E ys := by
    unfold contract E
    simp_rw [sub_mul, sum_sub_distrib]
  rw [heq]
  exact he

end Phi44.Proofs.Ord24
