module

public import SigmaModel.Proofs.Spin.Prediction.InductionBounds
public import SigmaModel.Proofs.Spin.Contraction.HarmonicRowDerivative

/-!
# Fixed-centre seminorms of linear combinations
The change of the linear reference in L5248–L5251 is controlled in the original
fixed-centre seminorm.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinContraction SpinPredictionBounds
open scoped ENNReal

/-- The triangle inequality for the fixed-centre seminorm of two local continuations. -/
theorem spinSemi_add_smul_le {S : Finset Lattice} {n m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b J u v c : ℝ}
    (o : S) (F G : (S → Amb n) → E)
    (hF : SpinTestNear b F) (hG : SpinTestNear b G)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : spinSemi o b J m F ≤ ENNReal.ofReal u)
    (hV : spinSemi o b J m G ≤ ENNReal.ofReal v) :
    spinSemi o b J m (F + c • G) ≤ ENNReal.ofReal (u + |c| * v) := by
  apply seminorm_le_of_real_bound
  intro q hq w hw
  have hdF := diff_at_good hF hq
  have hdG := diff_at_good hG hq
  rw [fderiv_add hdF (hdG.const_smul c), fderiv_const_smul hdG, add_apply, smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul, mul_assoc]
  exact add_le_add (semi_read_real hu hU q hq w hw)
    (mul_le_mul_of_nonneg_left (semi_read_real hv hV q hq w hw) (abs_nonneg c))

/-- A uniform derivative bound on fixed-centre velocities bounds both seminorms
of a tensor-valued test. The longitudinal axis is fixed by those velocities. -/
theorem spinSemi_from_derivative {S : Finset Lattice} {n l : ℕ}
    {b J C : ℝ} (hn : 2 ≤ n) (o : S) (F : (S → Amb n) → Tensor n l)
    (hF : SpinTestNear b F) (hC : 0 ≤ C)
    (h : ∀ q : Config S n, spinGood b 3 q → ∀ w, SpinVelocity o b q w →
      ‖fderiv ℝ F (ambientConfig q) w‖ ≤ C) :
    spinSemi o b J 6 F ≤ ENNReal.ofReal C ∧
      spinSemi o b J 10 (spinParallel o F) ≤ ENNReal.ofReal C := by
  have hsize (q : Config S n) : 1 ≤ (spinSize o b J q).toReal := by
    simpa using ENNReal.toReal_mono (size_finite o b J q) (size_one_le o b J q)
  constructor
  · apply seminorm_le_of_real_bound
    intro q hq w hw
    exact (h q hq w hw).trans (le_mul_of_one_le_right hC (one_le_pow₀ (hsize q)))
  · apply seminorm_le_of_real_bound
    intro q hq w hw
    rw [longitudinal_fixed_centre_deriv hn o q F (diff_at_good hF hq) w
      (centre_velocity_zero hw), Real.norm_eq_abs]
    exact ((abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_harmonic_le _ _)).trans
        (h q hq w hw))).trans (le_mul_of_one_le_right hC (one_le_pow₀ (hsize q)))

end SigmaModel.MobRadialBounds
