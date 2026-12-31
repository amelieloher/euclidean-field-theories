module

public import Phi44.Proofs.P1.Couple.TorusPairing
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-! The directional score estimate follows from the individual wave bounds
and translation invariance, as used in paper lines 3316–3318. -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped ENNReal

/-- After pushing a score field forward, its stationary second-moment
matrix gives the same uniform bound on every real directional score
as on the individual normalized waves. -/
public theorem coupling_directional_score_of_wave {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] (μ : Measure Ω) (F : Ω → TorusField N) (hF : Measurable F)
    (hL : ∀ x : TorusSite N, MemLp (fun z => F z x) 2 μ)
    (hshift : ∀ x y, (∫ z, F z x * F z (y + x) ∂μ) = ∫ z, F z 0 * F z y ∂μ)
    {K : ℝ} (hK : 0 ≤ K) (hV : ∀ j, (∫ z, ‖wave j (F z)‖ ^ 2 ∂μ) ≤ K ^ 2)
    (v : TorusField N) :
    (∫⁻ z, ENNReal.ofReal ((v ⬝ᵥ F z) ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt (∑ x, v x ^ 2)) := by
  let ν := μ.map F
  have hm (x y : TorusSite N) : AEStronglyMeasurable (fun z : TorusField N => z x * z y) ν :=
    ((measurable_pi_apply x).mul (measurable_pi_apply y)).aestronglyMeasurable
  have hI : ∀ x y, Integrable (fun z : TorusField N => z x * z y) ν :=
    fun x y => (integrable_map_measure (hm x y) hF.aemeasurable).mpr ((hL x).integrable_mul (hL y))
  have hshift' (x y : TorusSite N) :
      (∫ z, z x * z (y + x) ∂ν) = ∫ z, z 0 * z y ∂ν := by
    rw [integral_map hF.aemeasurable (hm x (y + x)), integral_map hF.aemeasurable (hm 0 y)]
    exact hshift x y
  have hv : Measurable (fun z : TorusField N => v ⬝ᵥ z) := by
    unfold dotProduct
    exact Finset.measurable_sum _ fun x _ => measurable_const.mul (measurable_pi_apply x)
  have hv2 : MemLp (fun z => v ⬝ᵥ F z) 2 μ := by
    unfold dotProduct
    exact memLp_finsetSum _ fun i _ => (hL i).const_mul _
  have hwave (j : TorusSite N) : Measurable (fun z : TorusField N => ‖wave j z‖ ^ 2) := by
    unfold wave
    fun_prop
  have hf (j : TorusSite N) : (∫ z, ‖wave j z‖ ^ 2 ∂ν) ≤ K ^ 2 := by
    rw [integral_map hF.aemeasurable (hwave j).aestronglyMeasurable]
    exact hV j
  have hq : (∫ z, (v ⬝ᵥ F z) ^ 2 ∂μ) ≤ K ^ 2 * ∑ x, v x ^ 2 := by
    rw [← integral_map hF.aemeasurable (hv.pow_const 2).aestronglyMeasurable,
      coupling_stationary_torus_pairing ν hI hshift' v]
    calc
      _ ≤ (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N,
          ‖Phi44.torusFourier (fun x => (v x : ℂ)) j‖ ^ 2 * K ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) (sq_nonneg _)) (by positivity)
      _ = _ := by
        have hparseval := (torusFourier N).2.2.1 (fun x => (v x : ℂ))
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← inv_pow] at hparseval
        rw [← Finset.sum_mul, ← mul_assoc, ← hparseval, mul_comm]
  rw [← ofReal_integral_eq_lintegral_ofReal hv2.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hq) (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK, ENNReal.ofReal_mul hK]

end Phi44.Proofs
