module

public import Phi44Eps.Proofs.S1112.Close.SpreadFlow
import Mathlib.Analysis.Calculus.MeanValue
import Phi44Eps.Proofs.S1112.Close.CompactTests

/-!
# Translations of `𝒩_{s,r}`

Paper `paper/phi44eps.tex`, lines 4430–4435: a translation by `a` changes `𝒩_{s,r}` by at most `C (r/s)^{αy_* - 1} (1 + |a|/s)`. For `r ≤ 2s` the total mass is enough. For `r > 2s` the derivative is integrated from `2s` to `r`;
the integral of `t^{αy_* - 2}` is of order `r^{αy_* - 1}` because `αy_* ≥ 3/2`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.ClosePoints

private theorem scalar_bound {p u : ℝ} (hu : 1 ≤ u) (hu2 : u ≤ 2) : 2 * u ^ p ≤ 4 * u ^ (p - 1) := by
  have h0 : 0 < u := by linarith
  rw [Real.rpow_sub_one h0.ne']
  have h1 : 0 < u ^ p := Real.rpow_pos_of_pos h0 _
  rw [← mul_div_assoc, le_div_iff₀ h0]
  nlinarith

variable {ε s r : ℝ} (H : SpreadData ε)

include H

private theorem SpreadData.crude (hs : 0 < s) (hsr : s < r) (a : Space) {ψ : Space → ℝ} (h1 : ∀ x, |ψ x| ≤ 1) :
    |∫ x, (ψ (x + a) - ψ x) ∂spreadLaw ε s r| ≤ 2 * (r / s) ^ (alphaExp ε * fixedMass ε) := by
  have := H.finite_spread hs hsr
  have h := norm_integral_le_of_norm_le_const (μ := spreadLaw ε s r) (f := fun x => ψ (x + a) - ψ x) (C := 2)
    (.of_forall fun x => (norm_sub_le _ _).trans (by simpa only [Real.norm_eq_abs, one_add_one_eq_two] using add_le_add (h1 _) (h1 _)))
  rwa [H.spread_univ hs hsr] at h

private theorem SpreadData.long (hs : 0 < s) (hsr : 2 * s ≤ r) (a : Space) {ψ : Space → ℝ} (hψ : IsCc ψ) (h1 : ∀ x, |ψ x| ≤ 1) :
    |∫ x, (ψ (x + a) - ψ x) ∂spreadLaw ε s r| ≤ 16 * (r / s) ^ (alphaExp ε * fixedMass ε - 1) * (1 + ‖a‖ / s) := by
  set p := alphaExp ε * fixedMass ε with hp
  have hl : 3 / 2 ≤ p := H.lower
  have hu : p ≤ 3 := H.upper
  have h2 {t : ℝ} (ht : 2 * s ≤ t) : s < t := by linarith
  choose! D hD hDb using fun t (ht : 2 * s ≤ t) => H.exists_deriv hs (h2 ht) a hψ h1
  -- the function with the derivative `p |a| (t/s)^p t⁻²`
  have hB (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => 16 + p * ‖a‖ / (s * (p - 1)) * (t / s) ^ (p - 1)) (p * ‖a‖ * ((t / s) ^ p / t ^ 2)) t := by
    have hts : 0 < t / s := div_pos ht hs
    have h := ((((hasDerivAt_id t).div_const s).rpow_const (p := p - 1) (.inl hts.ne')).const_mul (p * ‖a‖ / (s * (p - 1)))).const_add 16
    refine h.congr_deriv ?_
    have hp1 : p - 1 ≠ 0 := by linarith
    simp only [id]
    rw [Real.rpow_sub_one hts.ne', Real.rpow_sub_one hts.ne']
    field_simp
  have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 2 * s) (b := r) (f := fun t => ∫ x, (ψ (x + a) - ψ x) ∂spreadLaw ε s t) (f' := D)
    (B := fun t => 16 + p * ‖a‖ / (s * (p - 1)) * (t / s) ^ (p - 1)) (B' := fun t => p * ‖a‖ * ((t / s) ^ p / t ^ 2))
    (fun t ht => (hD t ht.1).continuousAt.continuousWithinAt) (fun t ht => (hD t ht.1).hasDerivWithinAt) ?_ (fun t ht => (hB t (hs.trans (h2 ht.1))).continuousAt.continuousWithinAt)
    (fun t ht => (hB t (hs.trans (h2 ht.1))).hasDerivWithinAt) (fun t ht => hDb t ht.1) (right_mem_Icc.2 hsr)
  · refine h3.trans ?_
    have hrs : 1 ≤ r / s := by rw [le_div_iff₀ hs]; linarith
    have h4 : 1 ≤ (r / s) ^ (p - 1) := Real.one_le_rpow hrs (by linarith)
    have h5 : p * ‖a‖ / (s * (p - 1)) ≤ 16 * (‖a‖ / s) := by
      rw [show p * ‖a‖ / (s * (p - 1)) = p / (p - 1) * (‖a‖ / s) by field_simp]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (zero_le_one.trans h4)
    linarith
  · refine (H.crude hs (h2 le_rfl) a h1).trans ?_
    have h4 : 2 * s / s = 2 := by field_simp
    have h5 : (2 : ℝ) ^ p ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
    have h6 : 0 ≤ p * ‖a‖ / (s * (p - 1)) * (2 * s / s) ^ (p - 1) := by
      have : 0 < p - 1 := by linarith
      have : 0 < p := by linarith
      positivity
    norm_num at h5
    rw [← hp, h4] at *
    linarith

/-- A translation by `a` changes `𝒩_{s,r}` by at most `16 (r/s)^{αy_* - 1} (1 + |a|/s)`. -/
theorem SpreadData.translate_le (hs : 0 < s) (hsr : s < r) (a : Space) {f : Space → ℝ} (hf : Measurable f) (h1 : ∀ x, |f x| ≤ 1) :
    |∫ x, (f (x + a) - f x) ∂spreadLaw ε s r| ≤ 16 * (r / s) ^ (alphaExp ε * fixedMass ε - 1) * (1 + ‖a‖ / s) := by
  have := H.finite_spread hs hsr
  have hb {g : Space → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) : ∫ x, (g (x + a) - g x) ∂spreadLaw ε s r = ∫ x, g x ∂(spreadLaw ε s r).map (· + a) - ∫ x, g x ∂spreadLaw ε s r := by
    rw [integral_map (by fun_prop) hg.aestronglyMeasurable]
    exact integral_sub (.of_bound (hg.comp (measurable_add_const a)).aestronglyMeasurable 1 (.of_forall fun x => hg1 _)) (.of_bound hg.aestronglyMeasurable 1 (.of_forall hg1))
  rw [hb hf h1]
  refine integral_sub_le_of_isCc _ _ (fun ψ hψ hψ1 => ?_) hf h1
  rw [← hb hψ.1.measurable hψ1]
  rcases le_total (2 * s) r with h | h
  · exact H.long hs h a hψ hψ1
  · have hrs : 1 ≤ r / s := by rw [le_div_iff₀ hs]; linarith
    refine (H.crude hs hsr a hψ1).trans ((scalar_bound hrs (by rw [div_le_iff₀ hs]; exact h)).trans ?_)
    have h4 : 0 ≤ (r / s) ^ (alphaExp ε * fixedMass ε - 1) := Real.rpow_nonneg (by linarith) _
    have h5 : 0 ≤ ‖a‖ / s := by positivity
    nlinarith

end Phi44Eps.Proofs.ClosePoints
