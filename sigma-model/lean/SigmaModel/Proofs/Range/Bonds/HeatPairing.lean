module

public import SigmaModel.Statements.Range.Bonds
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Scalar heat pairing in scaled time, including zero shift, P2:L6445–6450. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SigmaModel.RangeBonds

theorem bondW_centred {R n : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] (β : ℝ) (f : Site R R → ℝ) :
    ∫ q, relaxBondW μ β f q ∂μ = 0 := by
  unfold relaxBondW
  rw [integral_congr_ae (Lp.coeFn_sub _ _)]
  have h := (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (relaxBondEnergy (n := n) β f)).sub
    (Lp.coeFn_const 2 μ (∫ q, relaxBondEnergy (n := n) β f q ∂μ))
  rw [integral_congr_ae h]
  have hi : Integrable (relaxBondEnergy (n := n) β f) μ :=
    (relaxBondEnergy β f).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ q, relaxBondEnergy β f q -
    (∫ q', relaxBondEnergy β f q' ∂μ) ∂μ) = 0
  rw [integral_sub hi (integrable_const _)]
  simp

theorem scalar_pairing_scaled {ι : Type} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ]
    (hcl : Bg.Spectrum.IsClosedGraph (gradGraph μ)) (F G : FunL2 μ)
    (hF : ∫ q, F q ∂μ = 0) {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) :
    let C := fun t => (⟪G, heat μ (t / β) F⟫_ℂ).re
    (relaxScalarPairing (β * u) G F).re =
      C 0 - if 0 < u then u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * C t else 0 := by
  dsimp only
  have hs := ModelHeatSemigroup.proof μ hcl
  have hnorm (t : ℝ) : ‖heat μ t F‖ ≤ ‖F‖ :=
    ((heat μ t).le_opNorm F).trans (by
      simpa using mul_le_mul_of_nonneg_right (hs.2.2.2.1 t).2.2 (norm_nonneg F))
  by_cases hu' : 0 < u
  · rw [relaxScalarPairing, ite_eq_left (mul_pos hβ hu'), ite_eq_left hu']
    let h : ℝ → ℂ := fun t => (Real.exp (-(β * u) * t) : ℂ) * ⟪G, heat μ t F⟫_ℂ
    have hi : IntegrableOn h (Ioi 0) := by
      apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (mul_pos hβ hu')) 0).const_mul
        (‖G‖ * ‖F‖)).mono'
      · have hc : Continuous h := by
          unfold h
          exact (by fun_prop : Continuous fun t : ℝ =>
            (Real.exp (-(β * u) * t) : ℂ)).mul
            (continuous_const.inner (hs.1 F))
        exact hc.aestronglyMeasurable
      · refine ae_of_all _ fun t => ?_
        unfold h
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          mul_comm (‖G‖ * ‖F‖)]
        exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm G _).trans
          (mul_le_mul_of_nonneg_left (hnorm t) (norm_nonneg G))) (Real.exp_pos _).le
    have heq : (fun t => (h t).re) =
        fun t => Real.exp (-(β * u) * t) * (⟪G, heat μ t F⟫_ℂ).re := by
      funext t
      simp only [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hscale' := integral_comp_mul_left_Ioi
      (fun t => Real.exp (-(β * u) * t) * (⟪G, heat μ t F⟫_ℂ).re)
      0 (inv_pos.mpr hβ)
    have hre : (∫ t in Ioi (0 : ℝ), h t).re = ∫ t in Ioi (0 : ℝ), (h t).re :=
      (Complex.reCLM.integral_comp_comm hi).symm
    rw [heq] at hre
    have heq' : (fun t : ℝ => Real.exp (-(β * u) * (β⁻¹ * t)) *
        (⟪G, heat μ (β⁻¹ * t) F⟫_ℂ).re) =
        fun t => Real.exp (-u * t) * (⟪G, heat μ (t / β) F⟫_ℂ).re := by
      funext t
      congr 2
      · field_simp
      · rw [div_eq_mul_inv, mul_comm]
    rw [heq', mul_zero, inv_inv, smul_eq_mul] at hscale'
    change (⟪G, F⟫_ℂ - (↑(β * u) : ℂ) * ∫ t in Ioi (0 : ℝ), h t).re = _
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hre, zero_div, hs.2.1]
    simp only [one_apply_eq_self]
    linarith [congrArg (fun x : ℝ => u * x) hscale']
  · have hu0 : u = 0 := le_antisymm (le_of_not_gt hu') hu
    subst u
    simp [relaxScalarPairing, hF, hs.2.1]

end SigmaModel.RangeBonds
