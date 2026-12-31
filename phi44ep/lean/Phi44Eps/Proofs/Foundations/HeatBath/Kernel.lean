module

public import Phi44Eps.Proofs.Foundations.HeatBath.Law
public import Phi44Eps.Proofs.Foundations.HeatBath.Spin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The kernel `I_t` of the heat-bath dynamics

Paper `paper/phi44eps.tex`, e.heatbath.kernel, lines 9383–9393. The derivative of `I_t(x,y)` is the mean of the conditional covariance of `φ(x)` and `P_t φ(y)` given the other spins.
Both are increasing functions of one spin, so it is nonnegative, and it is at most `½ √b δ(P_t φ(y))(x) ≤ b e^{tbJ}(x,y)`.
-/

public section

open scoped Matrix

namespace Phi44Eps.Proofs.HeatBath

variable {X : Type*} [Fintype X] [DecidableEq X] {b : ℝ} {J : Matrix X X ℝ} (h : X → ℝ)

/-- The mean conditional covariance of `φ(x)` and `u` is `-E[φ(x) L u]`. -/
private theorem sum_spin_rate (hJ : J.IsSymm) (x : X) (u : (X → Bool) → ℝ) :
    ∑ σ, gibbs b J h σ * (spinField b σ x * -(isingRate b J h *ᵥ u) σ) =
      (∑ σ, 2 * √b * (plusProb b J h x σ * (1 - plusProb b J h x σ)) * (gibbs b J h (Function.update σ x true) + gibbs b J h (Function.update σ x false)) *
        (u (Function.update σ x true) - u (Function.update σ x false))) / 2 := by
  have h1 : ∑ σ, gibbs b J h σ * (spinField b σ x * -(isingRate b J h *ᵥ u) σ) = ∑ z, ∑ σ, gibbs b J h σ * (spinField b σ x * (u σ - resample b J h z u σ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [isingRate_mulVec, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h1, Finset.sum_eq_single x _ fun hx => absurd (Finset.mem_univ x) hx]
  · rw [sum_split x]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e1 := gibbs_update_true (b := b) h hJ x σ
    have e2 := gibbs_update_false (b := b) h hJ x σ
    simp only [resample_update, spinField_apply, Function.update_self, spinValue, ite_true, Bool.false_eq_true, ite_false]
    rw [show resample b J h x u σ = plusProb b J h x σ * u (Function.update σ x true) + (1 - plusProb b J h x σ) * u (Function.update σ x false) from rfl]
    linear_combination (√b * (1 - plusProb b J h x σ) * (u (Function.update σ x true) - u (Function.update σ x false))) * e1 +
      (√b * plusProb b J h x σ * (u (Function.update σ x true) - u (Function.update σ x false))) * e2
  · intro z _ hz
    have h2 : resample b J h z (fun σ => spinField b σ x) = fun σ => spinField b σ x := by
      refine resample_of_forall b J h z fun σ s => ?_
      rw [spinField_apply, Function.update_of_ne hz.symm, spinField_apply]
    have h3 := sum_gibbs_resample_symm (b := b) h hJ z (fun σ => spinField b σ x) u
    rw [h2] at h3
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h3, sub_self]

private theorem rate_nonneg (hJ : J.IsSymm) (x : X) {u : (X → Bool) → ℝ} (hu : Monotone u) :
    0 ≤ ∑ σ, gibbs b J h σ * (spinField b σ x * -(isingRate b J h *ᵥ u) σ) := by
  rw [sum_spin_rate h hJ]
  refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) two_pos.le
  have h1 : u (Function.update σ x false) ≤ u (Function.update σ x true) := by
    refine hu fun y => ?_
    rcases eq_or_ne y x with rfl | hy
    · simp
    · simp [hy]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (plusProb_nonneg b J h x σ) (sub_nonneg.2 (plusProb_le_one b J h x σ))))
    (add_pos (gibbs_pos b J h _) (gibbs_pos b J h _)).le) (sub_nonneg.2 h1)

private theorem rate_le (hJ : J.IsSymm) (x : X) (u : (X → Bool) → ℝ) :
    ∑ σ, gibbs b J h σ * (spinField b σ x * -(isingRate b J h *ᵥ u) σ) ≤ √b / 2 * flipChange u x := by
  have h1 : √b / 2 * flipChange u x =
      (∑ σ, √b / 2 * (gibbs b J h (Function.update σ x true) + gibbs b J h (Function.update σ x false)) * flipChange u x) / 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have := sum_split x (gibbs b J h)
    rw [sum_gibbs] at this
    linear_combination (√b / 2 * flipChange u x) * this
  rw [sum_spin_rate h hJ, h1]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) two_pos.le
  have hw := (add_pos (gibbs_pos b J h (Function.update σ x true)) (gibbs_pos b J h (Function.update σ x false))).le
  have hs := Real.sqrt_nonneg b
  have p0 := plusProb_nonneg b J h x σ
  have p1 := plusProb_le_one b J h x σ
  have hp : 2 * √b * (plusProb b J h x σ * (1 - plusProb b J h x σ)) ≤ √b / 2 := by
    nlinarith [mul_nonneg hs (sq_nonneg (2 * plusProb b J h x σ - 1))]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_flip_le u x σ)) ?_).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hw) (flipChange_nonneg u x))
  exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg p0 (sub_nonneg.2 p1))) hw

end Phi44Eps.Proofs.HeatBath

namespace Phi44Eps.Proofs

open HeatBath

/-- The kernel `I_t` (e.heatbath.kernel, lines 9383–9393). -/
theorem isingHeatBathKernel : Phi44Eps.IsingHeatBathKernel.Stmt := by
  intro X _ _ b J h hb hJ t x y ht
  simp only [law_real_singleton J h hb]
  set g : (X → Bool) → ℝ := fun σ => spinField b σ y with hg
  let D : ℝ → ℝ := fun s => ∑ σ, gibbs b J h σ * (spinField b σ x * (g σ - (isingHeatBath b J h s *ᵥ g) σ))
  let D' : ℝ → ℝ := fun s => ∑ σ, gibbs b J h σ * (spinField b σ x * -(isingRate b J h *ᵥ (isingHeatBath b J h s *ᵥ g)) σ)
  have hD (s : ℝ) : HasDerivAt D (D' s) s := by
    exact HasDerivAt.fun_sum fun σ _ =>
      (((hasDerivAt_isingHeatBath_mulVec b J h s g σ).const_sub (g σ)).const_mul (spinField b σ x)).const_mul (gibbs b J h σ)
  have hc : Continuous D' := by
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_const.mul (Continuous.neg ?_))
    exact continuous_finsetSum _ fun τ _ => continuous_const.mul (continuous_isingHeatBath_mulVec b J h g τ)
  have h0 : D 0 = 0 := by simp [D, isingHeatBath_zero]
  have hI : D t = ∫ s in (0 : ℝ)..t, D' s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) (hc.intervalIntegrable 0 t), h0, sub_zero]
  have hmono : Monotone g := fun σ τ hστ => spinField_mono b hστ y
  change 0 ≤ D t ∧ D t ≤ _
  rw [hI]
  refine ⟨intervalIntegral.integral_nonneg ht fun s hs => rate_nonneg h hJ.1 x (isingHeatBath_mono h hJ hs.1 hmono), ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t) ((continuous_const.mul (continuous_bond_exp b J x y)).intervalIntegrable 0 t) fun s hs => ?_
  refine (rate_le h hJ.1 x _).trans ((mul_le_mul_of_nonneg_left (flipChange_isingHeatBath_spin_le' h hb.le hJ hs.1 x y) (by positivity)).trans (le_of_eq ?_))
  linear_combination NormedSpace.exp ((s * b) • bondMatrix J) x y * Real.mul_self_sqrt hb.le

end Phi44Eps.Proofs
