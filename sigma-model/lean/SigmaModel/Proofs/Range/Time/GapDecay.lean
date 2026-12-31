module

public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Bg.Oper.HeatTime.HeatTime
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Gap contraction for scalar heat correlations, P2:L6617–6624.
Use the form inequality from the gap infimum, conservation of the mean,
and the split-time derivative of the diagonal heat pairing.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.RelaxTime

open Bg.Spectrum

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ}
  {μ : Measure (Config ι n)}

omit [MeasurableSpace ι] in
private theorem var_centred {f : FunL2 μ} (hf : (∫ q, f q ∂μ) = 0) :
    varL2 μ f = ‖f‖ ^ 2 := by
  unfold varL2
  simp only [hf, sub_zero]
  have h1 : ⟪f, f⟫_ℂ = ((∫ q, ‖f q‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp [inner_self_eq_norm_sq_to_K]
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 := congrArg Complex.re h1
  simpa [← Complex.ofReal_pow] using h2.symm

private theorem gap_form_bound {g : ℝ} (h : ENNReal.ofReal g ≤ gap μ)
    {p : WithLp 2 (FunL2 μ × FormL2 μ)} (hp : p ∈ gradGraph μ)
    (hc : (∫ q, p.fst q ∂μ) = 0) : g * ‖p.fst‖ ^ 2 ≤ ‖p.snd‖ ^ 2 := by
  rcases eq_or_ne p.fst 0 with h0 | h0
  · rw [h0, norm_zero]; simp
  have hpos : 0 < ‖p.fst‖ ^ 2 := by positivity
  have hv := var_centred hc
  have h1 : gap μ ≤ ENNReal.ofReal (‖p.snd‖ ^ 2 / varL2 μ p.fst) :=
    iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le (by rw [hv]; exact hpos) le_rfl))
  rw [hv] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans h1)
  rwa [le_div_iff₀ hpos] at h2

omit [MeasurableSpace ι] in
private theorem inner_const_one [IsFiniteMeasure μ] (f : FunL2 μ) :
    ⟪Lp.const 2 μ (1 : ℂ), f⟫_ℂ = ∫ q, f q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with q hq
  change (Lp.const 2 μ (1 : ℂ) : Config ι n → ℂ) q = 1 at hq
  rw [RCLike.inner_apply, hq]
  simp

/-- Heat of a centred function is centred. -/
theorem heat_mean_eq [IsFiniteMeasure μ] (hG : IsClosedGraph (gradGraph μ))
    (f : FunL2 μ) (t : ℝ) :
    (∫ q, heat μ t f q ∂μ) = ∫ q, f q ∂μ := by
  obtain ⟨_, _, _, hp, _, hconst⟩ := ModelHeatSemigroup.proof μ hG
  let c : FunL2 μ := Lp.const 2 μ 1
  have hc : heat μ t c = c := hconst t c (Lp.coeFn_const 2 μ 1)
  have hsa : (heat μ t).adjoint = heat μ t := (hp t).2.1
  rw [← inner_const_one, ← inner_const_one, ← ContinuousLinearMap.adjoint_inner_left,
    hsa, hc]

private theorem diagonal_half_time [IsFiniteMeasure μ] (hG : IsClosedGraph (gradGraph μ))
    (f : FunL2 μ) {t : ℝ} (ht : 0 ≤ t) :
    (⟪f, heat μ t f⟫_ℂ).re = ‖heat μ (t / 2) f‖ ^ 2 := by
  obtain ⟨_, _, hadd, hp, _, _⟩ := ModelHeatSemigroup.proof μ hG
  have hmul : heat μ t = heat μ (t / 2) * heat μ (t / 2) := by
    simpa only [show t / 2 + t / 2 = t by ring] using
      hadd (t / 2) (t / 2) (by positivity) (by positivity)
  have hsa : (heat μ (t / 2)).adjoint = heat μ (t / 2) := (hp _).2.1
  rw [hmul, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hsa]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem diagonal_derivative_bound [IsFiniteMeasure μ]
    (hG : IsClosedGraph (gradGraph μ)) {g : ℝ} (hg : ENNReal.ofReal g ≤ gap μ)
    (f : FunL2 μ) (hf : (∫ q, f q ∂μ) = 0) {t : ℝ} (ht : 0 < t) :
    ∃ z : ℝ, HasDerivAt (fun u => (⟪f, heat μ u f⟫_ℂ).re) z t ∧
      z ≤ -g * (⟪f, heat μ t f⟫_ℂ).re := by
  obtain ⟨P, hP, _, heq⟩ := ModelHeatCalculus.proof μ hG
  obtain ⟨d, hd, _, _, _, _⟩ := Bg.SpectrumSmoothing.proof _ _ _ P hP
    (t / 2) f (by positivity)
  have hd' : WithLp.toLp 2 (heat μ (t / 2) f, d) ∈ gradGraph μ := by
    rw [heq]; exact hd
  have hcent : (∫ q, heat μ (t / 2) f q ∂μ) = 0 :=
    (heat_mean_eq hG f (t / 2)).trans hf
  have hgap := gap_form_bound hg hd' hcent
  have hder := Bg.SpectrumCorrelationDerivative.proof _ _ _ P hP t f f d d ht hd hd
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hder
  refine ⟨(-⟪d, d⟫_ℂ).re, ?_, ?_⟩
  · simpa only [Function.comp_def, Complex.reCLM_apply, ← heq] using hreal
  · rw [Complex.neg_re, diagonal_half_time hG f ht.le]
    change -RCLike.re ⟪d, d⟫_ℂ ≤ _
    rw [inner_self_eq_norm_sq]
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd, neg_mul] using neg_le_neg hgap

/-- A gap lower bound gives exponential decay of every centred diagonal heat pairing. -/
theorem heat_diagonal_decay_of_gap [IsFiniteMeasure μ]
    (hG : IsClosedGraph (gradGraph μ)) {g : ℝ} (hg : ENNReal.ofReal g ≤ gap μ)
    (f : FunL2 μ) (hf : (∫ q, f q ∂μ) = 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (⟪f, heat μ t f⟫_ℂ).re ≤ (⟪f, heat μ s f⟫_ℂ).re * Real.exp (-(g * (t - s))) := by
  let C (u : ℝ) := (⟪f, heat μ u f⟫_ℂ).re
  let F (u : ℝ) := Real.exp (g * u) * C u
  obtain ⟨hc, _, _, _, _, _⟩ := ModelHeatSemigroup.proof μ hG
  have hC : Continuous C := Complex.continuous_re.comp (continuous_const.inner (hc f))
  have hF : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hC
  have hd (u : ℝ) (hu : 0 < u) :
      ∃ z : ℝ, HasDerivAt F z u ∧ z ≤ 0 := by
    obtain ⟨z, hz, hle⟩ := diagonal_derivative_bound hG hg f hf hu
    have he := ((hasDerivAt_id u).const_mul g).exp
    have h := he.mul hz
    refine ⟨_, h, ?_⟩
    change Real.exp (g * u) * (g * 1) * C u + Real.exp (g * u) * z ≤ 0
    calc
      _ = Real.exp (g * u) * (g * C u + z) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by
        change z ≤ -g * C u at hle
        linarith)
  have ha : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hF.continuousOn
    · intro u hu
      rw [interior_Ici] at hu
      obtain ⟨z, hz, _⟩ := hd u hu
      exact hz.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      obtain ⟨z, hz, hle⟩ := hd u hu
      rw [hz.deriv]
      exact hle
  have h := ha hs (hs.trans hst) hst
  change Real.exp (g * t) * C t ≤ Real.exp (g * s) * C s at h
  calc
    C t ≤ (Real.exp (g * s) * C s) / Real.exp (g * t) :=
      (le_div_iff₀ (Real.exp_pos _)).2 (by rwa [mul_comm (C t)])
    _ = C s * Real.exp (-(g * (t - s))) := by
      rw [mul_comm (Real.exp (g * s)), mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring

end SigmaModel.RelaxTime
