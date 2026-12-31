module

public import SigmaModel.Proofs.Spin.Prediction.LiftedMoments

/-! L3706. The half-cutoff exceptional event obeys the same superpolynomial
chord bound as the good event used for prediction. The union-bound argument
is the half-cutoff version of SpinPredictionBounds.window_tail. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory SpinPredictionBounds
open scoped ENNReal

theorem half_window_tail {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (M : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ {n : ℕ}, ∀ b ≥ b₀, ∀ o : Lattice,
      let S := spinWindow o (spinRadius 1 b)
      ∀ μ : Measure (Config S n),
        (∀ e ∈ spinBonds S, μ {q | Real.log b / 3 <
          Real.sqrt b * ‖(q e.2 : Amb n) - q e.1‖} ≤
          ENNReal.ofReal (C * Real.exp (-c * Real.log b ^ (3/2 : ℝ)))) →
        μ {q | ¬ spinGood b (1/2) q} ≤ ENNReal.ofReal (b ^ (-M)) := by
  obtain ⟨b₀,hb₀,H⟩ := superpolynomial_tail (M := M) hc (show 0 < (5:ℝ)^4*C by positivity) 40
  refine ⟨max b₀ (Real.exp 1), hb₀.trans_le (le_max_left _ _), ?_⟩
  intro n b hb o S μ htail
  have hbpos : 0 < b := by linarith [hb₀.trans_le ((le_max_left _ _).trans hb)]
  have hlog : 1 ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hb)
  have he (q : Config S n) (h : ¬ spinGood b (1/2) q) :
      q ∈ ⋃ e ∈ spinBonds S, {q : Config S n | Real.log b / 3 <
        Real.sqrt b * ‖(q e.2 : Amb n) - q e.1‖} := by
    unfold spinGood at h
    push Not at h
    obtain ⟨e, he, h⟩ := h
    have hg : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
    have hh := mul_lt_mul_of_pos_left h hg
    rw [spinNoise,show Real.sqrt b * (1/2 * (Real.sqrt b)⁻¹ * Real.log b^2) =
      (1/2)*Real.log b^2 by field_simp] at hh
    have hlog' : Real.log b / 3 ≤ (1/2)*Real.log b ^ 2 := by nlinarith
    exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he,hlog'.trans_lt hh⟩⟩
  have hcard : ((spinBonds S).card : ℝ) ≤ 5^4 * (1+Real.log b)^40 := by
    have hs : (S.card : ℝ) ≤ (5 * Real.log b^10)^2 := by
      have hr := SpinLinearBounds.radius_le_of_log_ge_one hlog
      have hpow : 1 ≤ Real.log b^10 := one_le_pow₀ hlog
      -- The lifted square has (2r+1)^2 sites.
      change ((spinWindow o (spinRadius 1 b)).card : ℝ) ≤ _
      have he (j : Fin 2) : (Finset.Icc (o j - (spinRadius 1 b : ℤ))
          (o j + (spinRadius 1 b : ℤ))).card = 2 * spinRadius 1 b + 1 := by
        rw [Int.card_Icc]
        omega
      simp only [spinWindow, Fintype.card_piFinset, he, Fin.prod_univ_two]
      push_cast
      have hle : 2*(spinRadius 1 b : ℝ)+1 ≤ 5*Real.log b^10 := by linarith
      simpa only [pow_two] using (sq_le_sq₀ (by positivity) (by positivity)).2 hle
    have hbonds : (spinBonds S).card ≤ S.card^2 := by
      unfold spinBonds
      exact (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_prod, pow_two])
    have hc' : ((spinBonds S).card : ℝ) ≤ (S.card : ℝ)^2 := by exact_mod_cast hbonds
    calc
      _ ≤ ((5*Real.log b^10)^2)^2 := hc'.trans (pow_le_pow_left₀ (by positivity) hs 2)
      _ ≤ _ := by rw [← pow_mul, mul_pow, ← pow_mul]; norm_num; gcongr; linarith
  refine (measure_mono he).trans ?_
  refine (measure_biUnion_finset_le (μ := μ) _ _).trans ?_
  refine (Finset.sum_le_sum htail).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (5^4 * (1+Real.log b)^40) * (C * Real.exp (-c * Real.log b^(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (5^4*C)*(1+Real.log b)^40 * Real.exp (-c*Real.log b^(3/2:ℝ)) := by ring
    _ ≤ _ := H b ((le_max_left _ _).trans hb)

end SigmaModel.SpinCovarianceProof
