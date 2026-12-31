module

public import SigmaModel.Defs.Exp.Opened
public import Mathlib.Analysis.Complex.Exponential

/-! Value bounds for the three opened powers, L1655–L1660. -/

public section

namespace SigmaModel.ExpIntegral

/-- The linear, quadratic and remainder parts of the exponential have a common value bound. -/
theorem powerPart_norm_le {𝕜 : Type} [RCLike 𝕜] (p : Fin 3) (z : 𝕜)
    (hz : ‖z‖ ≤ 1) : ‖StepOn.powerPart p z‖ ≤ Real.exp 1 * ‖z‖ ^ (p.val + 1) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  fin_cases p
  · change ‖z‖ ≤ Real.exp 1 * ‖z‖ ^ 1
    rw [pow_one]
    exact le_mul_of_one_le_left (norm_nonneg _) he
  · change ‖z ^ 2 / 2‖ ≤ Real.exp 1 * ‖z‖ ^ 2
    rw [norm_div, norm_pow, RCLike.norm_two]
    nlinarith [sq_nonneg ‖z‖, mul_nonneg (sub_nonneg.mpr he) (sq_nonneg ‖z‖)]
  · change ‖NormedSpace.exp z - 1 - z - z ^ 2 / 2‖ ≤ Real.exp 1 * ‖z‖ ^ 3
    have hex : ∃ φ : 𝕜 →+* ℂ, ∀ x, ‖φ x‖ = ‖x‖ := by
      rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
      · refine ⟨Complex.ofRealHom.comp (RCLike.realRingEquiv h).toRingHom, fun x => ?_⟩
        change ‖((RCLike.realRingEquiv h x : ℝ) : ℂ)‖ = ‖x‖
        rw [Complex.norm_real]
        exact (RCLike.realLinearIsometryEquiv h).norm_map x
      · exact ⟨(RCLike.complexRingEquiv h).toRingHom, RCLike.norm_to_complex⟩
    obtain ⟨φ, hφ⟩ := hex
    have hi : Isometry φ := Isometry.of_dist_eq fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφ]
    rw [← hφ (NormedSpace.exp z - 1 - z - z ^ 2 / 2), map_sub, map_sub,
      map_sub, map_one, map_div₀, map_pow, map_ofNat, NormedSpace.map_exp φ hi.continuous,
      ← Complex.exp_eq_exp_ℂ]
    have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (φ z) 3
    have hs : (∑ m ∈ Finset.range 3, (φ z) ^ m / m.factorial) =
        1 + φ z + (φ z)^2 / 2 := by norm_num [Finset.sum_range_succ]
    rw [hs, hφ] at hh
    rw [show Complex.exp (φ z) - 1 - φ z - (φ z)^2 / 2 =
      Complex.exp (φ z) - (1 + φ z + (φ z)^2 / 2) by ring]
    refine hh.trans ?_
    rw [mul_comm (‖z‖ ^ 3)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) (pow_nonneg (norm_nonneg _) _)

end SigmaModel.ExpIntegral
