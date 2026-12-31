module

public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-! Polynomial absolute moments on the full regional noise law,
LowWindowRetainedBound, L2026–L2036 and L2050–L2060. -/

public section

namespace SigmaModel.WindowRetained

open MeasureTheory ProbabilityTheory

/-- The coordinate maximum has moments with polynomial dependence on the
coordinate count and the covariance diagonal bound. -/
theorem coordinate_polynomial_moment (q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (cov : Matrix I I ℝ) (K : ℝ),
      cov.PosSemidef → 0 ≤ K → (∀ i, cov i i ≤ K) →
      (∫ z, (1 + ‖z‖) ^ q ∂Bg.gaussianCoords 0 cov) ≤
        C * (1 + (Fintype.card I : ℝ)) ^ q * (1 + Real.sqrt K) ^ q := by
  obtain ⟨C,hC,h⟩ := Bg.GaussianPolynomialMoment.proof q
  refine ⟨C,hC,?_⟩
  intro I _ _ cov K hcov hK hdiag
  obtain ⟨hi,hb⟩ := h cov K hcov hK hdiag
  let f (z : I → ℝ) := (1 + ‖z‖) ^ q
  have hf : Measurable f := by dsimp [f]; fun_prop
  change (∫ z, f z ∂Bg.gaussianCoords 0 cov) ≤ _
  rw [Bg.gaussianCoords, integral_map (WithLp.measurable_ofLp _ _).aemeasurable
    hf.aestronglyMeasurable]
  refine (integral_mono ?_ hi (fun z => ?_)).trans hb
  · exact hi.mono' (hf.comp (WithLp.measurable_ofLp _ _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]
        apply pow_le_pow_left₀ (by positivity)
        have hn : ‖z.ofLp‖ ≤ ‖z‖ := by
          apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
          intro i
          exact PiLp.norm_apply_le z i
        exact add_le_add (le_refl 1) hn)
  · dsimp [f]
    apply pow_le_pow_left₀ (by positivity)
    have hn : ‖z.ofLp‖ ≤ ‖z‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      exact PiLp.norm_apply_le z i
    exact add_le_add (le_refl 1) hn

end SigmaModel.WindowRetained
