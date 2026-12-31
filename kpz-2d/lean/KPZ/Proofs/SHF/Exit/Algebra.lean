module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance

/-!
# Proposition 7.2 of the SHF paper, Step 3: decorrelation in `L²`

`paper-shf/sections/07-polymer.tex:113–118`. Two centred variables `U₁, U₂` that are close in `L²`
(the gains at two nearby points, Step 1), each close to a variable `f_i` (Step 2), with `f₁, f₂`
independent, have a small standard deviation:
`‖U₁‖₂ ≤ ‖U₁ - U₂‖₂ + 2‖U₁ - f₁‖₂ + ‖U₂ - f₂‖₂` (`sqrt_integral_sq_le`).

Proof (a variant of the printed one, with `Ũ_i = f_i - E f_i` in place of the resampled
variables): `E[Ũ₁ Ũ₂] = 0`, so `‖Ũ₁‖ ≤ ‖Ũ₁ - Ũ₂‖`; and `‖U_i - Ũ_i‖ ≤ ‖U_i - f_i‖` since `U_i` is
centred. The triangle inequality in `L²(P)` concludes.
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace KPZ.SHF.ExitProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

omit [IsProbabilityMeasure P] in
private theorem norm_toLp_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp hf hf]
  simp only [sq]

omit [IsProbabilityMeasure P] in
private theorem norm_toLp_le {f : Ω → ℝ} (hf : MemLp f 2 P) {e : ℝ} (he : 0 ≤ e)
    (h : ∫ ω, f ω ^ 2 ∂P ≤ e ^ 2) : ‖hf.toLp f‖ ≤ e :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) he two_ne_zero).1 ((norm_toLp_sq hf) ▸ h)

omit [IsProbabilityMeasure P] in
private theorem norm_toLp_eq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  rw [← norm_toLp_sq hf, Real.sqrt_sq (norm_nonneg _)]

omit [IsProbabilityMeasure P] in
/-- From an `L²` bound to the second moment. -/
public theorem integral_sq_le_of_eLpNorm_le {f : Ω → ℝ} (hf : MemLp f 2 P) {e : ℝ} (he : 0 ≤ e)
    (h : eLpNorm f 2 P ≤ ENNReal.ofReal e) : ∫ ω, f ω ^ 2 ∂P ≤ e ^ 2 := by
  rw [← norm_toLp_sq hf, Lp.norm_toLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal he h) 2

/-- **Step 3 of the proof of Proposition 7.2.** -/
public theorem sqrt_integral_sq_le {U₁ U₂ f₁ f₂ : Ω → ℝ} (hU₁ : MemLp U₁ 2 P)
    (hU₂ : MemLp U₂ 2 P) (hf₁ : MemLp f₁ 2 P) (hf₂ : MemLp f₂ 2 P) (hm₁ : ∫ ω, U₁ ω ∂P = 0)
    (hm₂ : ∫ ω, U₂ ω ∂P = 0) (hind : IndepFun f₁ f₂ P) {e₀ e₁ e₂ : ℝ} (he₀ : 0 ≤ e₀)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (h₀ : ∫ ω, (U₁ ω - U₂ ω) ^ 2 ∂P ≤ e₀ ^ 2)
    (h₁ : ∫ ω, (U₁ ω - f₁ ω) ^ 2 ∂P ≤ e₁ ^ 2) (h₂ : ∫ ω, (U₂ ω - f₂ ω) ^ 2 ∂P ≤ e₂ ^ 2) :
    Real.sqrt (∫ ω, U₁ ω ^ 2 ∂P) ≤ e₀ + 2 * e₁ + e₂ := by
  set c₁ := ∫ ω, f₁ ω ∂P
  set c₂ := ∫ ω, f₂ ω ∂P
  have hg₁ : MemLp (fun ω => f₁ ω - c₁) 2 P := hf₁.sub (memLp_const c₁)
  have hg₂ : MemLp (fun ω => f₂ ω - c₂) 2 P := hf₂.sub (memLp_const c₂)
  set u₁ := hU₁.toLp U₁
  set u₂ := hU₂.toLp U₂
  set g₁ := hg₁.toLp _
  set g₂ := hg₂.toLp _
  -- the norms of the differences
  have hd₀ : ‖u₁ - u₂‖ ≤ e₀ := by
    rw [← MemLp.toLp_sub]
    exact norm_toLp_le _ he₀ h₀
  have hclose {U f : Ω → ℝ} (hU : MemLp U 2 P) (hf : MemLp f 2 P) (hm : ∫ ω, U ω ∂P = 0)
      (hg : MemLp (fun ω => f ω - ∫ ω, f ω ∂P) 2 P) {e : ℝ} (he : 0 ≤ e)
      (h : ∫ ω, (U ω - f ω) ^ 2 ∂P ≤ e ^ 2) : ‖hU.toLp U - hg.toLp _‖ ≤ e := by
    rw [← MemLp.toLp_sub]
    refine norm_toLp_le _ he ?_
    have hW : MemLp (fun ω => U ω - f ω) 2 P := hU.sub hf
    have hEW : ∫ ω, (U ω - f ω) ∂P = -∫ ω, f ω ∂P := by
      rw [integral_sub (hU.integrable one_le_two) (hf.integrable one_le_two), hm, zero_sub]
    have hvar := variance_le_expectation_sq hW.aestronglyMeasurable.aemeasurable.aestronglyMeasurable
    rw [variance_eq_integral hW.aestronglyMeasurable.aemeasurable] at hvar
    refine le_trans (le_of_eq ?_) (hvar.trans h)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply, hEW]
    ring
  have hd₁ : ‖u₁ - g₁‖ ≤ e₁ := hclose hU₁ hf₁ hm₁ hg₁ he₁ h₁
  have hd₂ : ‖u₂ - g₂‖ ≤ e₂ := hclose hU₂ hf₂ hm₂ hg₂ he₂ h₂
  -- the centred approximants are orthogonal
  have horth : ⟪g₁, g₂⟫_ℝ = 0 := by
    rw [inner_toLp hg₁ hg₂]
    exact hind.covariance_eq_zero hf₁ hf₂
  have hg₁le : ‖g₁‖ ≤ ‖g₁ - g₂‖ := by
    have h := norm_sub_sq_real g₁ g₂
    rw [horth, mul_zero, sub_zero] at h
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [h]
    nlinarith [sq_nonneg ‖g₂‖]
  have hnorm : ‖u₁‖ = Real.sqrt (∫ ω, U₁ ω ^ 2 ∂P) := norm_toLp_eq hU₁
  rw [← hnorm]
  have t1 : ‖u₁‖ ≤ ‖u₁ - g₁‖ + ‖g₁‖ := by
    simpa using norm_add_le (u₁ - g₁) g₁
  have t2 : ‖g₁ - g₂‖ ≤ ‖u₁ - g₁‖ + ‖u₁ - u₂‖ + ‖u₂ - g₂‖ := by
    have e : g₁ - g₂ = -(u₁ - g₁) + (u₁ - u₂) + (u₂ - g₂) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

end KPZ.SHF.ExitProof
