module

public import SigmaModel.Proofs.Tilt.PathTerm.Holder

/-!
# Averaged integrals for TiltIntermediate (P2:L5661–5664)
The two gain factors use their second moments, along with the second moment of the chord
or of the failure indicator. The anchor and the draw are averaged together.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Integration first over the sample, then over the finite uniform anchor. -/
@[expose] noncomputable def average (Q : ι → Measure Ω) (f : ι → Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ x, ∫⁻ ω, f x ω ∂Q x) / Fintype.card ι

theorem average_mono {Q : ι → Measure Ω} {f g : ι → Ω → ℝ≥0∞}
    (h : ∀ x, ∀ᵐ ω ∂Q x, f x ω ≤ g x ω) :
    average Q f ≤ average Q g :=
  ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ => lintegral_mono_ae (h x)) _

theorem average_add (Q : ι → Measure Ω) (f g : ι → Ω → ℝ≥0∞) (hf : ∀ x, Measurable (f x)) :
    average Q (fun x ω => f x ω + g x ω) = average Q f + average Q g := by
  simp only [average, lintegral_add_left (hf _), Finset.sum_add_distrib, ENNReal.add_div]

theorem average_sum {κ : Type*} (Q : ι → Measure Ω) (S : Finset κ)
    (f : κ → ι → Ω → ℝ≥0∞) (hf : ∀ i x, Measurable (f i x)) :
    average Q (fun x ω => ∑ i ∈ S, f i x ω) = ∑ i ∈ S, average Q (f i) := by
  classical
  simp only [average, lintegral_finsetSum _ (fun i _ => hf i _), div_eq_mul_inv,
    Finset.sum_mul]
  rw [Finset.sum_comm]

theorem average_mul_const (Q : ι → Measure Ω) (f : ι → Ω → ℝ≥0∞) (a : ℝ≥0∞)
    (hf : ∀ x, Measurable (f x)) :
    average Q (fun x ω => a * f x ω) = a * average Q f := by
  simp only [average, lintegral_const_mul _ (hf _), ← Finset.mul_sum, mul_div_assoc]

/-- Cauchy–Schwarz for one cost and the geometric mean of the two gains. -/
theorem average_mul_sqrt_mul_le [Nonempty ι] (Q : ι → Measure Ω)
    (f g₁ g₂ : ι → Ω → ℝ≥0∞)
    (hf : ∀ x, Measurable (f x)) (h₁ : ∀ x, Measurable (g₁ x))
    (h₂ : ∀ x, Measurable (g₂ x)) (A B : ℝ≥0∞)
    (hA : average Q (fun x ω => (f x ω)^2) ≤ A^2)
    (hB₁ : average Q (fun x ω => (g₁ x ω)^2) ≤ B^2)
    (hB₂ : average Q (fun x ω => (g₂ x ω)^2) ≤ B^2) :
    average Q (fun x ω => (g₁ x ω)^(1/2 : ℝ) * (g₂ x ω)^(1/2 : ℝ) * f x ω) ≤ B*A := by
  let F : Fin 3 → ι → Ω → ℝ≥0∞ := ![fun x ω => (g₁ x ω)^2,
    fun x ω => (g₂ x ω)^2, fun x ω => (f x ω)^2]
  let w : Fin 3 → ℝ := ![1/4, 1/4, 1/2]
  have hF : ∀ j x, AEMeasurable (F j x) (Q x) := by
    intro j x
    fin_cases j
    · exact ((h₁ x).pow_const (2:ℕ)).aemeasurable
    · exact ((h₂ x).pow_const (2:ℕ)).aemeasurable
    · exact ((hf x).pow_const (2:ℕ)).aemeasurable
  have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j <;> norm_num [w]
  have hsum : ∑ j, w j = 1 := by norm_num [w, Fin.sum_univ_three]
  have h := average_lintegral_prod_rpow_le Q F hF w hw hsum
  have hpow (a : ℝ≥0∞) (p : ℝ) : (a^2)^p = a^(2*p) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [Fin.prod_univ_three] at h
  change average Q (fun x ω => ((g₁ x ω)^2)^(1/4 : ℝ) *
    ((g₂ x ω)^2)^(1/4 : ℝ) * ((f x ω)^2)^(1/2 : ℝ)) ≤
      (average Q (fun x ω => (g₁ x ω)^2))^(1/4 : ℝ) *
      (average Q (fun x ω => (g₂ x ω)^2))^(1/4 : ℝ) *
      (average Q (fun x ω => (f x ω)^2))^(1/2 : ℝ) at h
  simp only [hpow] at h
  norm_num at h
  refine h.trans ?_
  have hG₁ := ENNReal.rpow_le_rpow hB₁ (by norm_num : (0:ℝ) ≤ 1/4)
  have hG₂ := ENNReal.rpow_le_rpow hB₂ (by norm_num : (0:ℝ) ≤ 1/4)
  have hF' := ENNReal.rpow_le_rpow hA (by norm_num : (0:ℝ) ≤ 1/2)
  refine (mul_le_mul' (mul_le_mul' hG₁ hG₂) hF').trans_eq ?_
  simp only [hpow]
  norm_num
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

end SigmaModel.TiltIntermediate
