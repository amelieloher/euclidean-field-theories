module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
public import Phi44Eps.Proofs.S9.ChainEquation.Calculus
public import Phi44Eps.Proofs.S9.ChainEquation.Wiener
import Phi44Eps.Proofs.S9.ChainEquation.Completion

/-!
# The integral of the inverse root against the noise

Paper `paper/phi44eps.tex`, line 2993. Let `M` be a Gaussian motion with the covariance `S_t dt`, and let `A_t S_t A_tᵀ = 1`. Then `∫ A dM` is an additive noise with the covariance `1`, for
every filtration for which `M` is adapted and has independent increments.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Phi44Eps.Proofs.ChainEquation

variable {X Ω : Type} [Fintype X] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {M : ℝ → Ω → X → ℝ} {S A : ℝ → Matrix X X ℝ}

/-- An increment of `∫ a dF` depends on the increments of `F` only. -/
private theorem pathIntegral_sub {a : ℝ → Matrix X X ℝ} {F : ℝ → X → ℝ} (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) (hF : Continuous F) (u v : ℝ) (x : X) :
    pathIntegral a F v x - pathIntegral a F u x = ∑ y, (a v x y * (F v y - F u y) - ∫ r in u..v, deriv (fun r => a r x y) r * (F r y - F u y)) := by
  rw [pathIntegral, pathIntegral, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hd : Continuous (deriv fun r => a r x y) := (ha x y).continuous_deriv le_rfl
  have hi (b c : ℝ) : IntervalIntegrable (fun r => deriv (fun r => a r x y) r * F r y) volume b c := (continuous_entry_deriv ha hF x y).intervalIntegrable b c
  have h1 : ∫ r in u..v, deriv (fun r => a r x y) r = a v x y - a u x y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => ((ha x y).differentiable one_ne_zero r).hasDerivAt) (hd.intervalIntegrable u v)
  have h2 : IntervalIntegrable (fun r => deriv (fun r => a r x y) r * F u y) volume u v := (hd.mul continuous_const).intervalIntegrable u v
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hi u v) h2, intervalIntegral.integral_mul_const, h1, ← intervalIntegral.integral_interval_sub_left (hi 0 v) (hi 0 u)]
  ring

/-- The integral `∫_u^v a dF` is measurable for a σ-algebra for which the increments of `F` after `u` are. -/
private theorem measurable_increment {Ω : Type*} [MeasurableSpace Ω] {N : ℝ → Ω → X → ℝ} {a : ℝ → Matrix X X ℝ} (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) {u v : ℝ} (huv : u ≤ v)
    (hc : ∀ ω, Continuous fun t => N t ω) (hN : ∀ r ∈ Icc u v, Measurable (N r)) :
    Measurable fun ω (x : X) => ∑ y, (a v x y * N v ω y - ∫ r in u..v, deriv (fun r => a r x y) r * N r ω y) := by
  refine Measurable.of_eval fun x => Finset.measurable_fun_sum _ fun y _ => ?_
  refine (((measurable_pi_apply y).comp (hN v ⟨huv, le_rfl⟩)).const_mul _).sub (measurable_integral huv (fun ω => ?_) fun r hr => ?_)
  · exact ((ha x y).continuous_deriv le_rfl).mul ((continuous_apply y).comp (hc ω))
  · exact ((measurable_pi_apply y).comp (hN r hr)).const_mul _

theorem measurable_pathIntegral {Ω : Type*} [MeasurableSpace Ω] {N : ℝ → Ω → X → ℝ} {a : ℝ → Matrix X X ℝ} (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ ω, Continuous fun t => N t ω) (hN : ∀ r ∈ Icc 0 t, Measurable (N r)) : Measurable fun ω => pathIntegral a (fun t => N t ω) t :=
  measurable_increment ha ht hc hN

/-- **`∫ A dM` is an additive noise with the covariance `1`.** -/
theorem additive_of_motion [DecidableEq X] (h : IsGaussianMotion S M P) (hS : ∀ y z, Continuous fun t => S t y z) (hA : ∀ x y, ContDiff ℝ 1 fun t => A t x y)
    (hone : ∀ t, A t * S t * (A t).transpose = 1) (h0 : ∀ ω, M 0 ω = 0) {𝓕 : Filtration ℝ m} (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (M t))
    (hind : ∀ u, 0 ≤ u → ∃ m' : MeasurableSpace Ω, Indep m' (𝓕 u) P ∧ ∀ v, u ≤ v → Measurable[m'] fun ω => M v ω - M u ω) (T : ℝ) :
    IsAdditiveNoise 𝓕 (fun _ => 1) T (fun t ω => pathIntegral A (fun t => M t ω) t) P := by
  have hcont := h.continuous
  refine ⟨fun ω => pathIntegral_zero (h0 ω), fun t ht => ?_, fun ω => (continuous_pathIntegral hA (h.continuous ω)).continuousOn, fun u v hu huv _ => ?_, fun u v hu huv _ ξ => ?_⟩
  · exact @measurable_increment X _ Ω (𝓕 t) M A hA 0 t ht.1 h.continuous fun r hr => (hm r hr.1).mono (𝓕.mono hr.2) le_rfl
  · have e : (fun ω => pathIntegral A (fun t => M t ω) v - pathIntegral A (fun t => M t ω) u) =
        fun ω x => ∑ y, (A v x y * (M v ω - M u ω) y - ∫ r in u..v, deriv (fun r => A r x y) r * (M r ω - M u ω) y) := by
      funext ω x
      exact pathIntegral_sub hA (hcont ω) u v x
    have hc (ω : Ω) : Continuous fun r => M r ω - M u ω := (hcont ω).sub continuous_const
    obtain ⟨m', hm', hN⟩ := hind u hu
    refine indep_of_indep_of_le_left hm' (Measurable.comap_le ?_)
    rw [e]
    exact @measurable_increment X _ Ω m' (fun r ω => M r ω - M u ω) A hA u v huv hc fun r hr => hN r hr.1
  · let a : ℝ → X → ℝ := fun r y => ∑ x, ξ x * A r x y
    have ha (y : X) : ContDiff ℝ 1 fun r => a r y := ContDiff.sum fun x _ => contDiff_const.mul (hA x y)
    have hda (r : ℝ) (y : X) : deriv (fun r => a r y) r = ∑ x, ξ x * deriv (fun r => A r x y) r :=
      (HasDerivAt.fun_sum fun x _ => (((hA x y).differentiable one_ne_zero r).hasDerivAt.const_mul (ξ x))).deriv
    have e1 (ω : Ω) : ∑ x, ξ x * (pathIntegral A (fun t => M t ω) v x - pathIntegral A (fun t => M t ω) u x) =
        ∑ y, (a v y * (M v ω y - M u ω y) - ∫ r in u..v, deriv (fun r => a r y) r * (M r ω y - M u ω y)) := by
      have hi (x y : X) : IntervalIntegrable (fun r => ξ x * (deriv (fun r => A r x y) r * (M r ω y - M u ω y))) volume u v :=
        (continuous_const.mul (((hA x y).continuous_deriv le_rfl).mul (((continuous_apply y).comp (h.continuous ω)).sub continuous_const))).intervalIntegrable u v
      have h1 (y : X) : ∫ r in u..v, deriv (fun r => a r y) r * (M r ω y - M u ω y) = ∑ x, ξ x * ∫ r in u..v, deriv (fun r => A r x y) r * (M r ω y - M u ω y) := by
        simp only [hda, Finset.sum_mul, mul_assoc]
        rw [intervalIntegral.integral_finsetSum fun x _ => hi x y]
        exact Finset.sum_congr rfl fun x _ => intervalIntegral.integral_const_mul _ _
      simp only [pathIntegral_sub hA (h.continuous ω) u v]
      rw [Finset.sum_congr rfl fun y _ => congrArg (a v y * (M v ω y - M u ω y) - ·) (h1 y)]
      simp only [a, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    have e2 (r : ℝ) : ∑ z, a r z * ∑ y, a r y * S r y z = ∑ x, ∑ y, ξ x * (1 : Matrix X X ℝ) x y * ξ y := by
      have h1 : a r = Matrix.vecMul ξ (A r) := rfl
      have h2 : ∑ z, a r z * ∑ y, a r y * S r y z = dotProduct (Matrix.vecMul ξ (A r * S r)) (Matrix.mulVec (A r).transpose ξ) := by
        rw [← Matrix.vecMul_vecMul, Matrix.mulVec_transpose, ← h1, dotProduct_comm]
        rfl
      rw [h2, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hone]
      simp only [dotProduct, Matrix.vecMul, Finset.sum_mul]
      rw [Finset.sum_comm]
    have key := charFun_integral h hS ha hu huv
    simp only [e2] at key
    simp only [e1]
    exact key

end Phi44Eps.Proofs.ChainEquation
