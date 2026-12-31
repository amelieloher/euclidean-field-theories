module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz

/-!
# Multiplication by a locally Lipschitz function in the form domain

Let `f` be in the form domain of the law `e^{-U'}`, with the gradient `V`, and let `h` be locally Lipschitz with `h² e^{-U} ≤ K² e^{-U'}` and `|∂h|² e^{-U} ≤ K² e^{-U'}`. Then `h f` is in the form domain
of the law `e^{-U}`, with the gradient `h V + f ∂h` (`HasFormGradient.mul`). For `U = U'` this is the product rule (`paper/phi44eps.tex`, line 7640), for `h = 1` the comparison of two laws (line 6205), and for
`h = e^{U-U'}` the product with a density (line 6341).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Phi44Eps.Proofs.FormDomain

variable {X : Type} [Fintype X] {U U' : (X → ℝ) → ℝ}

theorem ac_gibbsMeasure (hU : Continuous U) : volume ≪ gibbsMeasure U :=
  withDensity_absolutelyContinuous' (by fun_prop) (Eventually.of_forall fun φ => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')

private theorem eLpNorm_gibbs {E : Type*} [NormedAddCommGroup E] (hU : Continuous U) {G : (X → ℝ) → E} (hG : AEStronglyMeasurable G (gibbsMeasure U)) :
    eLpNorm G 2 (gibbsMeasure U) = (∫⁻ φ, ENNReal.ofReal (‖G φ‖ ^ 2 * Real.exp (-U φ))) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hG, gibbsMeasure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine lintegral_congr fun φ => ?_
  rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp

/-- Comparison of the norms of two laws. -/
theorem eLpNorm_gibbs_le {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] (hU : Continuous U) (hU' : Continuous U') {G : (X → ℝ) → E} {g : (X → ℝ) → E'} {K : ℝ} (hK : 0 ≤ K)
    (hG : AEStronglyMeasurable G (gibbsMeasure U)) (hg : AEStronglyMeasurable g (gibbsMeasure U'))
    (h : ∀ᵐ φ : X → ℝ, ‖G φ‖ ^ 2 * Real.exp (-U φ) ≤ K ^ 2 * (‖g φ‖ ^ 2 * Real.exp (-U' φ))) : eLpNorm G 2 (gibbsMeasure U) ≤ ENNReal.ofReal K * eLpNorm g 2 (gibbsMeasure U') := by
  rw [eLpNorm_gibbs hU hG, eLpNorm_gibbs hU' hg]
  have hK' : ENNReal.ofReal K = ENNReal.ofReal (K ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg K) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hK]
  rw [hK', ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
  filter_upwards [h] with φ hφ
  rw [← ENNReal.ofReal_mul (sq_nonneg K)]
  exact ENNReal.ofReal_le_ofReal hφ

variable [DecidableEq X]

/-- The product rule in the form domain, with a change of the law. -/
theorem HasFormGradient.mul (hU : Continuous U) (hU' : Continuous U') [IsFiniteMeasure (gibbsMeasure U)] {h : (X → ℝ) → ℝ} (hh : LocallyLipschitz h) {K : ℝ} (hK : 0 ≤ K)
    (h₁ : ∀ φ, h φ ^ 2 * Real.exp (-U φ) ≤ K ^ 2 * Real.exp (-U' φ)) (h₂ : ∀ᵐ φ : X → ℝ, ‖gradE h φ‖ ^ 2 * Real.exp (-U φ) ≤ K ^ 2 * Real.exp (-U' φ))
    {f : (X → ℝ) → ℝ} {V : (X → ℝ) → EuclideanSpace ℝ X} (hf : HasFormGradient (gibbsMeasure U') f V) :
    HasFormGradient (gibbsMeasure U) (fun φ => h φ * f φ) (fun φ => h φ • V φ + f φ • gradE h φ) := by
  obtain ⟨F, hF₁, hF₂⟩ := hf.exists_seq
  obtain ⟨hf₂, hV₂, -⟩ := hf
  have ac : gibbsMeasure U ≪ gibbsMeasure U' := (gibbsMeasure_ac U).trans (ac_gibbsMeasure hU')
  have hhm : AEStronglyMeasurable h (gibbsMeasure U) := hh.continuous.aestronglyMeasurable
  have hdm : AEStronglyMeasurable (gradE h) (gibbsMeasure U) := (gradE_measurable h).aestronglyMeasurable
  -- the two bounds
  have b₁ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (X → ℝ) → E} (hg : AEStronglyMeasurable g (gibbsMeasure U')) :
      eLpNorm (fun φ => h φ • g φ) 2 (gibbsMeasure U) ≤ ENNReal.ofReal K * eLpNorm g 2 (gibbsMeasure U') := by
    refine eLpNorm_gibbs_le hU hU' hK (hhm.smul (hg.mono_ac ac)) hg (Eventually.of_forall fun φ => ?_)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc h φ ^ 2 * ‖g φ‖ ^ 2 * Real.exp (-U φ) = ‖g φ‖ ^ 2 * (h φ ^ 2 * Real.exp (-U φ)) := by ring
      _ ≤ ‖g φ‖ ^ 2 * (K ^ 2 * Real.exp (-U' φ)) := mul_le_mul_of_nonneg_left (h₁ φ) (sq_nonneg _)
      _ = _ := by ring
  have b₂ {g : (X → ℝ) → ℝ} (hg : AEStronglyMeasurable g (gibbsMeasure U')) : eLpNorm (fun φ => g φ • gradE h φ) 2 (gibbsMeasure U) ≤ ENNReal.ofReal K * eLpNorm g 2 (gibbsMeasure U') := by
    refine eLpNorm_gibbs_le hU hU' hK ((hg.mono_ac ac).smul hdm) hg (h₂.mono fun φ hφ => ?_)
    rw [norm_smul, mul_pow]
    calc ‖g φ‖ ^ 2 * ‖gradE h φ‖ ^ 2 * Real.exp (-U φ) = ‖g φ‖ ^ 2 * (‖gradE h φ‖ ^ 2 * Real.exp (-U φ)) := by ring
      _ ≤ ‖g φ‖ ^ 2 * (K ^ 2 * Real.exp (-U' φ)) := mul_le_mul_of_nonneg_left hφ (sq_nonneg _)
      _ = _ := by ring
  have fin {a : ℝ≥0∞} (ha : a < ⊤) : ENNReal.ofReal K * a < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha
  have hm₁ : MemLp (fun φ => h φ * f φ) 2 (gibbsMeasure U) := (b₁ hf₂.aestronglyMeasurable).trans_lt (fin hf₂)
  have hm₂ : MemLp (fun φ => h φ • V φ) 2 (gibbsMeasure U) := (b₁ hV₂.aestronglyMeasurable).trans_lt (fin hV₂)
  have hm₃ : MemLp (fun φ => f φ • gradE h φ) 2 (gibbsMeasure U) := (b₂ hf₂.aestronglyMeasurable).trans_lt (fin hf₂)
  have hFm (n : ℕ) : AEStronglyMeasurable ((F n).1 - f) (gibbsMeasure U') := (F n).2.1.continuous.aestronglyMeasurable.sub hf₂.aestronglyMeasurable
  have hGm (n : ℕ) : AEStronglyMeasurable (gradE (F n).1 - V) (gibbsMeasure U') := (gradE_measurable _).aestronglyMeasurable.sub hV₂.aestronglyMeasurable
  have hFl (n : ℕ) : LocallyLipschitz (F n).1 := ((F n).2.1.of_le (by simp)).locallyLipschitz
  -- the approximations
  have hap (n : ℕ) : HasFormGradient (gibbsMeasure U) (fun φ => h φ * (F n).1 φ) (fun φ => h φ • gradE (F n).1 φ + (F n).1 φ • gradE h φ) := by
    refine (hasFormGradient_of_compactSupport (gibbsMeasure_ac U) (locallyLipschitz_mul hh (hFl n)) (F n).2.2.mul_left).congr EventuallyEq.rfl ?_
    filter_upwards [(gibbsMeasure_ac U).ae_le (ae_differentiableAt_of_locallyLipschitz hh)] with φ hφ
    exact gradE_mul hφ ((F n).2.1.differentiable (by simp) φ)
  have hz {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0)) : Tendsto (fun n => ENNReal.ofReal K * a n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofReal_ne_top)
  refine .of_tendsto hap hm₁ (hm₂.add hm₃) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hz hF₁) (fun _ => zero_le) fun n => ?_
    refine le_of_eq_of_le (congrArg (eLpNorm · 2 (gibbsMeasure U)) ?_) (b₁ (hFm n))
    funext φ
    simp only [Pi.sub_apply, smul_eq_mul]
    ring
  · have hsum := (hz hF₂).add (hz hF₁)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
    have e : ((fun φ => h φ • gradE (F n).1 φ + (F n).1 φ • gradE h φ) - fun φ => h φ • V φ + f φ • gradE h φ) =
        (fun φ => h φ • (gradE (F n).1 - V) φ) + fun φ => ((F n).1 - f) φ • gradE h φ := by
      funext φ
      simp only [Pi.sub_apply, Pi.add_apply, smul_sub, sub_smul]
      abel
    rw [e]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (b₁ (hGm n)) (b₂ (hFm n)))

end Phi44Eps.Proofs.FormDomain
