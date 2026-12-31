module

public import SigmaModel.Defs.Gradient

/-!
# Variance and mean in the scalar form space

The continuous variance used for closure and the centred Poincaré bound
(P2:L6330, L6342–6346).

-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.RelaxGap

/-- The probability-law mean is the pairing against the constant one. -/
theorem inner_one_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) :
    ⟪Lp.const 2 μ (1 : ℂ), f⟫_ℂ = ∫ q, f q ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ)] with q hq
  rw [hq]
  simp

/-- The squared L² norm is the integral of the pointwise squared norm. -/
theorem norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  have h : ⟪f, f⟫_ℂ = ((∫ q, ‖f q‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine Eq.trans ?_ integral_ofReal
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
      simp [inner_self_eq_norm_sq_to_K])
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' := congrArg Complex.re h
  simpa [← Complex.ofReal_pow] using h'

variable {ι : Type*} {n : ℕ} {μ : Measure (Config ι n)}

/-- Variance is the squared L² norm after subtracting the mean. -/
theorem var_formula [IsFiniteMeasure μ] (f : FunL2 μ) :
    varL2 μ f = ‖f - Lp.const 2 μ (∫ q, f q ∂μ)‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  unfold varL2
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f (Lp.const 2 μ (∫ q, f q ∂μ)),
    Lp.coeFn_const (p := 2) (μ := μ) (∫ q, f q ∂μ)] with q a b
  rw [a, Pi.sub_apply, b]
  rfl

/-- On centred functions the variance is the squared norm. -/
theorem var_centred {f : FunL2 μ} (hf : (∫ q, f q ∂μ) = 0) :
    varL2 μ f = ‖f‖ ^ 2 := by
  simp [varL2, hf, norm_sq_eq_integral]

/-- Variance is continuous on the scalar L² space of a finite law. -/
theorem continuous_var [IsFiniteMeasure μ] :
    Continuous fun f : FunL2 μ => varL2 μ f := by
  have hint : Continuous fun f : FunL2 μ => ∫ q, f q ∂μ := by
    simp_rw [← inner_one_eq_integral]
    fun_prop
  simp_rw [var_formula]
  have hc : Continuous fun c : ℂ => (Lp.const 2 μ c : FunL2 μ) :=
    (Lp.constL 2 μ ℝ : ℂ →L[ℝ] FunL2 μ).continuous
  exact (continuous_id.sub (hc.comp hint)).norm.pow 2

/-- The infimum defining the gap gives the centred Poincaré bound. -/
theorem poincare_of_gap [MeasurableSpace ι] {g : ℝ} (h : ENNReal.ofReal g ≤ gap μ)
    {p : WithLp 2 (FunL2 μ × FormL2 μ)} (hp : p ∈ gradGraph μ)
    (hc : (∫ q, p.fst q ∂μ) = 0) : g * ‖p.fst‖ ^ 2 ≤ ‖p.snd‖ ^ 2 := by
  rcases eq_or_ne p.fst 0 with h0 | h0
  · rw [h0, norm_zero]
    simp
  have hpos : 0 < ‖p.fst‖ ^ 2 := by positivity
  have hv := var_centred hc
  have h1 : gap μ ≤ ENNReal.ofReal (‖p.snd‖ ^ 2 / varL2 μ p.fst) :=
    iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le (by rw [hv]; exact hpos) le_rfl))
  rw [hv] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans h1)
  rwa [le_div_iff₀ hpos] at h2

end SigmaModel.RelaxGap
