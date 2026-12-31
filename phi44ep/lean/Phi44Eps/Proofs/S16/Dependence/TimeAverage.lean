module

public import Phi44Eps.Defs.S16.Response
public import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.S16.Form.Law
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The response is an average over the time

Paper `paper/phi44eps.tex`, e.obs.timekernel, line 6680: `Γ_κ^{ρ,h}(b,b') = ∫₀^∞ κ e^{-κt} (cov(X_b(0), X_{b'}(0)) - cov(X_b(0), X_{b'}(t))) dt`. So if the time correlations of two bases differ by
at most `D` at every time, then the responses differ by at most `2D` (`abs_response_sub_le`).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.Dependence

open ObsForm

variable {M : ObsModel}

/-- The correlation `⟨X_b - E[X_b], e^{t𝓛}(X_{b'} - E[X_{b'}])⟩` of the stationary diffusion of `(R,h)`. -/
@[expose] noncomputable def timeCorr (M : ObsModel) (R : ℝ≥0∞) (h b b' : M.Fld) (t : ℝ) : ℝ :=
  ⟪obsClass M R h b, diffusionSemigroup (M.energyRoot R) (M.etaLaw R h) t (obsClass M R h b')⟫_ℝ

private theorem integral_rate {κ : ℝ} (hκ : 0 < κ) : IntegrableOn (fun t : ℝ => κ * Real.exp (-κ * t)) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) = 1 := by
  refine ⟨(exp_neg_integrableOn_Ioi 0 hκ).const_mul κ, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hκ) 0, mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div_cancel hκ.ne']

/-- **The time average** (e.obs.timekernel, line 6680). -/
private theorem response_eq_average (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b b' : M.Fld) :
    IntegrableOn (fun t => κ * Real.exp (-κ * t) * timeCorr M R h b b' t) (Ioi 0) ∧
      M.response R h κ b b' = timeCorr M R h b b' 0 - ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * timeCorr M R h b b' t := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  obtain ⟨U, hU, e⟩ := exists_etaLaw_eq_gibbsMeasure hM hb
  set f := obsClass M R h b with hf
  set g := obsClass M R h b' with hg
  obtain ⟨-, -, -, -, hcon, hcont, hres⟩ := (diffusionSemigroupProperties (TorusSite M.N) (M.energyRoot R) U (isUnit_det_energyRoot hM hb) hU (M.etaLaw R h) e hP).2 g
  have hi : IntegrableOn (fun t => (κ * Real.exp (-κ * t)) • diffusionSemigroup (M.energyRoot R) (M.etaLaw R h) t g) (Ioi 0) := by
    refine Integrable.mono' ((integral_rate hκ).1.mul_const ‖g‖) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul (by fun_prop : Continuous fun t : ℝ => κ * Real.exp (-κ * t)).continuousOn (hcont.mono Ioi_subset_Ici_self)) measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hcon t (le_of_lt ht)) (by positivity)
  have e1 (t : ℝ) : ⟪f, (κ * Real.exp (-κ * t)) • diffusionSemigroup (M.energyRoot R) (M.etaLaw R h) t g⟫_ℝ = κ * Real.exp (-κ * t) * timeCorr M R h b b' t :=
    real_inner_smul_right _ _ _
  refine ⟨(hi.const_inner f).congr (ae_of_all _ e1), ?_⟩
  have e0 : timeCorr M R h b b' 0 = ⟪f, g⟫_ℝ := by simp [timeCorr, diffusionSemigroup, hf, hg]
  rw [response_eq hM hb, Semigroup.resolventCLM_apply, inner_sub_right, ← hf, ← hg, hres κ hκ, ← integral_inner hi f, e0]
  simp only [e1]

/-- **Two responses are as close as the correlations** (lines 6689–6692). -/
theorem abs_response_sub_le (hM : M.IsAdmissible) {R : ℝ≥0∞} {h h' : M.Fld} (hb : M.IsBase R h) (hb' : M.IsBase R h') {κ : ℝ} (hκ : 0 < κ) (b b' : M.Fld) {D : ℝ}
    (hD : ∀ t : ℝ, 0 ≤ t → |timeCorr M R h b b' t - timeCorr M R h' b b' t| ≤ D) : |M.response R h κ b b' - M.response R h' κ b b'| ≤ 2 * D := by
  obtain ⟨i1, e1⟩ := response_eq_average hM hb hκ b b'
  obtain ⟨i2, e2⟩ := response_eq_average hM hb' hκ b b'
  obtain ⟨i3, e3⟩ := integral_rate hκ
  have h1 : |∫ t in Ioi (0 : ℝ), (κ * Real.exp (-κ * t) * timeCorr M R h b b' t - κ * Real.exp (-κ * t) * timeCorr M R h' b b' t)| ≤ D := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i3.mul_const D) ?_).trans_eq (by rw [integral_mul_const, e3, one_mul])
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hD t (le_of_lt ht)) (by positivity)
  rw [integral_sub i1 i2] at h1
  have h0 := hD 0 le_rfl
  rw [e1, e2, two_mul]
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add h0 h1))
  congr 1
  ring

end Phi44Eps.Proofs.Dependence
