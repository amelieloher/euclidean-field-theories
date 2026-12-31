module

public import Phi44Eps.Statements.Foundations.FndA.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral `∫₀^∞ (t - sin t) t^{-7/2} dt = (8/15)√(π/2)`

Background A6 (`Phi44Eps.SineIntegral.Stmt`), paper line 4605. The proof uses Tonelli's theorem twice, for nonnegative kernels on the quadrant.

* With the kernel `s^{5/2} (t - sin t) e^{-st}`: `Γ(7/2) ∫₀^∞ (t - sin t) t^{-7/2} dt = ∫₀^∞ s^{1/2}/(1+s²) ds`.
* With the kernel `s^{1/2} e^{-u(1+s²)}`: `∫₀^∞ s^{1/2}/(1+s²) ds = ½ Γ(3/4) ∫₀^∞ u^{-3/4} e^{-u} du = ½ Γ(3/4) Γ(1/4) = π/√2`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs

namespace SineIntegral

/-- Tonelli's theorem on the quadrant, for a nonnegative kernel with integrable sections. -/
private theorem tonelli {F : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} (hF : Measurable (Function.uncurry F)) (h0 : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ), 0 ≤ F t s)
    (h1 : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (F t) (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), F t s = a t)
    (h2 : ∀ s ∈ Ioi (0 : ℝ), IntegrableOn (fun t => F t s) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), F t s = b s) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (a t) = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (b s) := by
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (a t)
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (F t s) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [← (h1 t ht).2, ofReal_integral_eq_lintegral_ofReal (h1 t ht).1 ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => h0 t ht s hs))]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F t s) := lintegral_lintegral_swap hF.ennreal_ofReal.aemeasurable
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (b s) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        rw [← (h2 s hs).2, ofReal_integral_eq_lintegral_ofReal (h2 s hs).1 ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => h0 t ht s hs))]

/-- `∫₀^∞ (t - sin t) e^{-st} dt = 1/s² - 1/(1+s²)`. -/
private theorem laplace_sub_sin {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (t - Real.sin t) * Real.exp (-(s * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t - Real.sin t) * Real.exp (-(s * t)) = 1 / s ^ 2 - 1 / (1 + s ^ 2) := by
  have hq : (1 + s ^ 2) ≠ 0 := by positivity
  have hs0 : s ≠ 0 := hs.ne'
  set G : ℝ → ℝ := fun t => Real.exp (-(s * t)) * ((s * Real.sin t + Real.cos t) / (1 + s ^ 2) - t / s - 1 / s ^ 2) with hG
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G ((t - Real.sin t) * Real.exp (-(s * t))) t := fun t _ => by
    have e1 : HasDerivAt (fun t : ℝ => Real.exp (-(s * t))) (Real.exp (-(s * t)) * (-(s * 1))) t := ((hasDerivAt_id t).const_mul s).neg.exp
    have e2 : HasDerivAt (fun t : ℝ => (s * Real.sin t + Real.cos t) / (1 + s ^ 2) - t / s - 1 / s ^ 2)
        ((s * Real.cos t + -Real.sin t) / (1 + s ^ 2) - 1 / s) t :=
      ((((Real.hasDerivAt_sin t).const_mul s).add (Real.hasDerivAt_cos t)).div_const _ |>.sub ((hasDerivAt_id t).div_const s)).sub_const _
    refine (e1.mul e2).congr_deriv ?_
    field_simp
    ring
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (t - Real.sin t) * Real.exp (-(s * t)) := fun t ht =>
    mul_nonneg (sub_nonneg.2 (Real.sin_le (le_of_lt ht))) (Real.exp_pos _).le
  have hE : Tendsto (fun t : ℝ => Real.exp (-(s * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)
  have hT : Tendsto (fun t : ℝ => t * Real.exp (-(s * t))) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
    simpa only [Real.rpow_one, neg_mul] using this
  have hB : Tendsto (fun t : ℝ => Real.exp (-(s * t)) * (s * Real.sin t + Real.cos t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => Real.exp (-(s * t)) * (s + 1)) (fun t => ?_) (by simpa using hE.mul_const (s + 1))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ (Real.abs_cos_le_one t))) (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le (Real.abs_sin_le_one t)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h := ((hB.div_const (1 + s ^ 2)).sub (hT.div_const s)).sub (hE.div_const (s ^ 2))
    simp only [zero_div, sub_zero] at h
    refine h.congr fun t => ?_
    simp only [hG]
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  simp only [hG, mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  ring

/-- `∫₀^∞ s^{q-1} e^{-ts} ds = Γ(q) t^{-q}`. -/
private theorem gamma_section {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => s ^ (q - 1) * Real.exp (-(s * t))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ (q - 1) * Real.exp (-(s * t)) = t ^ (-q) * Real.Gamma q := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := q - 1) (p := 1) (by linarith) one_pos ht
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (q := q - 1) (p := 1) one_pos (by linarith) ht
  have e : ∀ s : ℝ, -t * s = -(s * t) := fun s => by ring
  simp only [Real.rpow_one, e] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  simp

/-- The first use of Tonelli's theorem. -/
private theorem step_one :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t - Real.sin t) * (t ^ (-(7 / 2 : ℝ)) * Real.Gamma (7 / 2))) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (1 / 2 : ℝ) * (1 / (1 + s ^ 2))) := by
  refine tonelli (F := fun t s => (t - Real.sin t) * (s ^ (7 / 2 - 1 : ℝ) * Real.exp (-(s * t)))) (by fun_prop) (fun t ht s hs => ?_) (fun t ht => ?_) fun s hs => ?_
  · exact mul_nonneg (sub_nonneg.2 (Real.sin_le (le_of_lt ht))) (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)
  · obtain ⟨h1, h2⟩ := gamma_section (q := 7 / 2) (by norm_num) ht
    exact ⟨h1.const_mul _, by rw [integral_const_mul, h2]⟩
  · obtain ⟨h1, h2⟩ := laplace_sub_sin hs
    have e : (fun t : ℝ => (t - Real.sin t) * (s ^ (7 / 2 - 1 : ℝ) * Real.exp (-(s * t)))) =
        fun t => s ^ (7 / 2 - 1 : ℝ) * ((t - Real.sin t) * Real.exp (-(s * t))) := funext fun t => by ring
    rw [e]
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul, h2]
    have hs' : (0 : ℝ) < s := hs
    have e2 : s ^ (7 / 2 - 1 : ℝ) = s ^ (1 / 2 : ℝ) * s ^ 2 := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs']
      norm_num
    rw [e2]
    field_simp
    ring

/-- The second use of Tonelli's theorem. -/
private theorem step_two :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (1 / 2 : ℝ) * (1 / (1 + s ^ 2))) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ (1 / 4 - 1 : ℝ) * (1 / 2 * Real.Gamma (3 / 4))) := by
  refine tonelli (F := fun s u => s ^ (1 / 2 : ℝ) * Real.exp (-(u * (1 + s ^ 2)))) (by fun_prop) (fun s hs u _ => ?_) (fun s _ => ?_) fun u hu => ?_
  · exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
  · obtain ⟨h1, h2⟩ := gamma_section (q := 1) (t := 1 + s ^ 2) one_pos (by positivity)
    simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, mul_one] at h1 h2
    exact ⟨h1.const_mul _, by rw [integral_const_mul, h2, Real.rpow_neg_one]; simp only [one_div]⟩
  · have hu' : (0 : ℝ) < u := hu
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 / 2) (p := 2) (by norm_num) two_pos hu'
    have h2 := integral_rpow_mul_exp_neg_mul_rpow (q := 1 / 2) (p := 2) two_pos (by norm_num) hu'
    have e : (fun s : ℝ => s ^ (1 / 2 : ℝ) * Real.exp (-(u * (1 + s ^ 2)))) = fun s => Real.exp (-u) * (s ^ (1 / 2 : ℝ) * Real.exp (-u * s ^ (2 : ℝ))) :=
      funext fun s => by
        rw [Real.rpow_two, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    rw [e]
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul, h2]
    norm_num
    ring

/-- `½ Γ(3/4) Γ(1/4) = π/√2`. -/
private theorem gamma_quarter : Real.Gamma (1 / 4) * (1 / 2 * Real.Gamma (3 / 4)) = Real.pi / √2 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
  have h2 : √2 ≠ 0 := by positivity
  have h3 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.Gamma (1 / 4) * (1 / 2 * Real.Gamma (3 / 4)) = 1 / 2 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) := by ring
    _ = Real.pi / √2 := by rw [h]; field_simp

/-- `Γ(7/2) = (15/8)√π`. -/
private theorem gamma_seven_halves : Real.Gamma (7 / 2) = 15 / 8 * √Real.pi := by
  rw [show (7 / 2 : ℝ) = 1 / 2 + 1 + 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- The value of the lower integral. -/
private theorem lintegral_eq :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t - Real.sin t) * (t ^ (-(7 / 2 : ℝ)) * Real.Gamma (7 / 2))) = ENNReal.ofReal (Real.pi / √2) := by
  have h1 := (Real.GammaIntegral_convergent (s := 1 / 4) (by norm_num)).mul_const (1 / 2 * Real.Gamma (3 / 4))
  rw [step_one, step_two, ← ofReal_integral_eq_lintegral_ofReal h1, integral_mul_const, ← Real.Gamma_eq_integral (by norm_num), gamma_quarter]
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u hu => ?_)
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hu) _)) (mul_nonneg (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).le)

end SineIntegral

open Phi44Eps.Proofs.SineIntegral in
/-- **The integral `∫₀^∞ (t - sin t) t^{-7/2} dt = (8/15)√(π/2)`**, absolutely convergent (A6; paper line 4605). -/
theorem sineIntegral : Phi44Eps.SineIntegral.Stmt := by
  have hΓ : 0 < Real.Gamma (7 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  set f : ℝ → ℝ := fun t => (t - Real.sin t) * (t ^ (-(7 / 2 : ℝ)) * Real.Gamma (7 / 2)) with hf
  have hm : Measurable f := by fun_prop
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht =>
    mul_nonneg (sub_nonneg.2 (Real.sin_le (le_of_lt ht))) (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) hΓ.le))
  have hi : IntegrableOn f (Ioi 0) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0, lintegral_eq]
    exact ENNReal.ofReal_lt_top
  have hv : ∫ t in Ioi (0 : ℝ), f t = Real.pi / √2 := by
    rw [integral_eq_lintegral_of_nonneg_ae h0 hm.aestronglyMeasurable, lintegral_eq, ENNReal.toReal_ofReal (by positivity)]
  have e : (fun t : ℝ => (t - Real.sin t) * t ^ (-(7 / 2 : ℝ))) = fun t => f t * (Real.Gamma (7 / 2))⁻¹ := funext fun t => by
    simp only [hf]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    exact hi.mul_const _
  · rw [e, integral_mul_const, hv, gamma_seven_halves, Real.sqrt_div Real.pi_pos.le]
    have h1 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have h2 : √2 ≠ 0 := by positivity
    have h3 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    field_simp
    linear_combination -h3

end Phi44Eps.Proofs
