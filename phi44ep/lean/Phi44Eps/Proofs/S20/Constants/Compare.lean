module

public import Phi44Eps.Proofs.S20.Constants.Weights

/-!
# Comparison of integrals over three momenta (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9148–9177. Let `a_i` be close to `b_i` with the relative error `δ`, except for momenta that are at most `β` or at least `T`, where the relative error is only bounded. Then the integrals of
`a₁(p₁) a₂(p₂) a₃(p₁+p₂)` and `b₁(p₁) b₂(p₂) b₃(p₁+p₂)` differ by at most `C (δ + β + 1/T)`, if the second integrand is bounded by the weight `dom α`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerConst

/-- The relative error of a multiplier at the momentum `q`. -/
@[expose] noncomputable def relErr (c δ β T : ℝ) (q : Space) : ℝ := δ + (if ‖q‖ ≤ β then c else 0) + (if T ≤ ‖q‖ then c else 0)

/-- `a` is close to `b`. -/
structure CloseTo (c δ β T : ℝ) (a b : Space → ℝ) : Prop where
  measurable_left : Measurable a
  measurable_right : Measurable b
  nonneg : ∀ q, 0 < ‖q‖ → 0 ≤ a q
  le : ∀ q, 0 < ‖q‖ → a q ≤ c * b q
  sub_le : ∀ q, 0 < ‖q‖ → |a q - b q| ≤ relErr c δ β T q * b q

private theorem prod_sub_le {c a₁ a₂ a₃ b₁ b₂ b₃ e₁ e₂ e₃ : ℝ} (hc : 1 ≤ c) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) (h₃ : 0 ≤ b₃) (f₂ : 0 ≤ a₂) (f₃ : 0 ≤ a₃)
    (g₂ : a₂ ≤ c * b₂) (g₃ : a₃ ≤ c * b₃) (i₁ : |a₁ - b₁| ≤ e₁ * b₁) (i₂ : |a₂ - b₂| ≤ e₂ * b₂) (i₃ : |a₃ - b₃| ≤ e₃ * b₃)
    (k₁ : 0 ≤ e₁) (k₂ : 0 ≤ e₂) (k₃ : 0 ≤ e₃) : |a₁ * a₂ * a₃ - b₁ * b₂ * b₃| ≤ c ^ 2 * ((e₁ + e₂ + e₃) * (b₁ * b₂ * b₃)) := by
  have hc0 : 0 ≤ c := by linarith
  have hW : 0 ≤ b₁ * b₂ * b₃ := by positivity
  have t₁ : |(a₁ - b₁) * a₂ * a₃| ≤ c ^ 2 * (e₁ * (b₁ * b₂ * b₃)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg f₂, abs_of_nonneg f₃]
    calc _ ≤ e₁ * b₁ * (c * b₂) * (c * b₃) := by gcongr
      _ = _ := by ring
  have t₂ : |b₁ * (a₂ - b₂) * a₃| ≤ c ^ 2 * (e₂ * (b₁ * b₂ * b₃)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg f₃]
    calc _ ≤ b₁ * (e₂ * b₂) * (c * b₃) := by gcongr
      _ = c * (e₂ * (b₁ * b₂ * b₃)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hc two_ne_zero) (by positivity)
  have t₃ : |b₁ * b₂ * (a₃ - b₃)| ≤ c ^ 2 * (e₃ * (b₁ * b₂ * b₃)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
    calc _ ≤ b₁ * b₂ * (e₃ * b₃) := by gcongr
      _ = 1 * (e₃ * (b₁ * b₂ * b₃)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hc) (by positivity)
  calc _ = |(a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ c ^ 2 * (e₁ * (b₁ * b₂ * b₃)) + c ^ 2 * (e₂ * (b₁ * b₂ * b₃)) + c ^ 2 * (e₃ * (b₁ * b₂ * b₃)) := add_le_add (add_le_add t₁ t₂) t₃
    _ = _ := by ring

private theorem relErr_mul_le {c δ β T x W D : ℝ} (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hT : 0 < T) (hW : 0 ≤ W) (hx : 0 ≤ x) (hD : 0 ≤ D) (h : W * (1 + x) ≤ c * D) :
    (δ + (if x ≤ β then c else 0) + (if T ≤ x then c else 0)) * W ≤ c ^ 2 * ((δ + 1 / T) * D + if x ≤ β then D else 0) := by
  have hc0 : 0 ≤ c := by linarith
  have h1 : W ≤ c * D := by nlinarith
  have h2 : c * D ≤ c ^ 2 * D := mul_le_mul_of_nonneg_right (le_self_pow₀ hc two_ne_zero) hD
  have t1 : δ * W ≤ c ^ 2 * (δ * D) := (mul_le_mul_of_nonneg_left (h1.trans h2) hδ).trans_eq (by ring)
  have t2 : (if x ≤ β then c else 0) * W ≤ c ^ 2 * if x ≤ β then D else 0 := by
    split_ifs
    · exact (mul_le_mul_of_nonneg_left h1 hc0).trans_eq (by ring)
    · simp
  have t3 : (if T ≤ x then c else 0) * W ≤ c ^ 2 * (1 / T * D) := by
    split_ifs with hx'
    · have h3 : T * W ≤ c * D := by nlinarith
      calc c * W = c * (1 / T) * (T * W) := by field_simp
        _ ≤ c * (1 / T) * (c * D) := by gcongr
        _ = _ := by ring
    · rw [zero_mul]; positivity
  calc _ = δ * W + (if x ≤ β then c else 0) * W + (if T ≤ x then c else 0) * W := by ring
    _ ≤ _ := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-- The comparison. -/
theorem exists_triple_compare (c : ℝ) (hc : 1 ≤ c) : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 5 → ∀ δ β T : ℝ, 0 ≤ δ → 0 < β → 0 < T →
    ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Space → ℝ, CloseTo c δ β T a₁ b₁ → CloseTo c δ β T a₂ b₂ → CloseTo c δ β T a₃ b₃ → (∀ q, 0 ≤ b₁ q) → (∀ q, 0 ≤ b₂ q) → (∀ q, 0 ≤ b₃ q) →
    (∀ p : Space × Space, 0 < ‖p.1‖ → 0 < ‖p.2‖ → 0 < ‖p.1 + p.2‖ → b₁ p.1 * b₂ p.2 * b₃ (p.1 + p.2) * (1 + (‖p.1‖ + ‖p.2‖ + ‖p.1 + p.2‖)) ≤ c * dom (alphaExp ε) p) →
    |(∫ p : Space × Space, a₁ p.1 * a₂ p.2 * a₃ (p.1 + p.2)) - ∫ p : Space × Space, b₁ p.1 * b₂ p.2 * b₃ (p.1 + p.2)| ≤ K * (δ + β + 1 / T) := by
  obtain ⟨M, hM, h⟩ := exists_dom_bounds
  have hc0 : 0 < c := by linarith
  refine ⟨3 * c ^ 4 * M, by positivity, fun ε hε hε1 δ β T hδ hβ hT a₁ a₂ a₃ b₁ b₂ b₃ h₁ h₂ h₃ n₁ n₂ n₃ hW => ?_⟩
  obtain ⟨hi, htot, hsmall⟩ := h ε hε hε1
  obtain ⟨s1, s2, s3⟩ := hsmall β hβ
  set D := dom (alphaExp ε)
  have hD (p) : 0 ≤ D p := dom_nonneg _ p
  have m1 : MeasurableSet {p : Space × Space | ‖p.1‖ ≤ β} := measurableSet_le (by fun_prop) measurable_const
  have m2 : MeasurableSet {p : Space × Space | ‖p.2‖ ≤ β} := measurableSet_le (by fun_prop) measurable_const
  have m3 : MeasurableSet {p : Space × Space | ‖p.1 + p.2‖ ≤ β} := measurableSet_le (by fun_prop) measurable_const
  have ha : Measurable fun p : Space × Space => a₁ p.1 * a₂ p.2 * a₃ (p.1 + p.2) :=
    ((h₁.measurable_left.comp measurable_fst).mul (h₂.measurable_left.comp measurable_snd)).mul (h₃.measurable_left.comp (measurable_fst.add measurable_snd))
  have hb : Measurable fun p : Space × Space => b₁ p.1 * b₂ p.2 * b₃ (p.1 + p.2) :=
    ((h₁.measurable_right.comp measurable_fst).mul (h₂.measurable_right.comp measurable_snd)).mul (h₃.measurable_right.comp (measurable_fst.add measurable_snd))
  have hWle : ∀ᵐ p : Space × Space, b₁ p.1 * b₂ p.2 * b₃ (p.1 + p.2) ≤ c * D p := by
    filter_upwards [ae_norm_pos] with p ⟨p1, p2, p3⟩
    refine le_trans ?_ (hW p p1 p2 p3)
    exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (n₁ _) (n₂ _)) (n₃ _)) (by linarith)
  have ib : Integrable fun p : Space × Space => b₁ p.1 * b₂ p.2 * b₃ (p.1 + p.2) := by
    refine (hi.const_mul c).mono' hb.aestronglyMeasurable (hWle.mono fun p hp => ?_)
    rwa [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (n₁ _) (n₂ _)) (n₃ _))]
  have ia : Integrable fun p : Space × Space => a₁ p.1 * a₂ p.2 * a₃ (p.1 + p.2) := by
    refine (ib.const_mul (c ^ 3)).mono' ha.aestronglyMeasurable ?_
    filter_upwards [ae_norm_pos] with p ⟨p1, p2, p3⟩
    have u1 := h₁.nonneg _ p1
    have u2 := h₂.nonneg _ p2
    have u3 := h₃.nonneg _ p3
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg u1 u2) u3)]
    calc _ ≤ c * b₁ p.1 * (c * b₂ p.2) * (c * b₃ (p.1 + p.2)) :=
          mul_le_mul (mul_le_mul (h₁.le _ p1) (h₂.le _ p2) u2 (mul_nonneg hc0.le (n₁ _))) (h₃.le _ p3) u3 (mul_nonneg (mul_nonneg hc0.le (n₁ _)) (mul_nonneg hc0.le (n₂ _)))
      _ = _ := by ring
  have i1 := hi.indicator m1
  have i2 := hi.indicator m2
  have i3 := hi.indicator m3
  rw [← integral_sub ia ib, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((((hi.const_mul (3 * (δ + 1 / T))).add i1).add i2).add i3 |>.const_mul (c ^ 4)) ?_).trans ?_
  · filter_upwards [ae_norm_pos] with p ⟨p1, p2, p3⟩
    have hW0 : 0 ≤ b₁ p.1 * b₂ p.2 * b₃ (p.1 + p.2) := mul_nonneg (mul_nonneg (n₁ _) (n₂ _)) (n₃ _)
    have e0 (q : Space) : 0 ≤ relErr c δ β T q := by unfold relErr; split_ifs <;> linarith
    have hWp := hW p p1 p2 p3
    have hle (x : ℝ) (hx : x ≤ ‖p.1‖ + ‖p.2‖ + ‖p.1 + p.2‖) : b₁ p.1 * b₂ p.2 * b₃ (p.1 + p.2) * (1 + x) ≤ c * D p :=
      (mul_le_mul_of_nonneg_left (by linarith) hW0).trans hWp
    have r1 := relErr_mul_le (β := β) hc hδ hT hW0 p1.le (hD p) (hle _ (by linarith))
    have r2 := relErr_mul_le (β := β) hc hδ hT hW0 p2.le (hD p) (hle _ (by linarith))
    have r3 := relErr_mul_le (β := β) hc hδ hT hW0 p3.le (hD p) (hle _ (by linarith))
    have hmain := prod_sub_le hc (n₁ p.1) (n₂ p.2) (n₃ (p.1 + p.2)) (h₂.nonneg _ p2) (h₃.nonneg _ p3) (h₂.le _ p2) (h₃.le _ p3) (h₁.sub_le _ p1) (h₂.sub_le _ p2) (h₃.sub_le _ p3)
      (e0 _) (e0 _) (e0 _)
    rw [Real.norm_eq_abs]
    refine hmain.trans ?_
    simp only [Pi.add_apply, indicator, mem_ofPred_eq]
    have hsum : (relErr c δ β T p.1 + relErr c δ β T p.2 + relErr c δ β T (p.1 + p.2)) * (b₁ p.1 * b₂ p.2 * b₃ (p.1 + p.2)) ≤
        c ^ 2 * ((δ + 1 / T) * D p + if ‖p.1‖ ≤ β then D p else 0) + c ^ 2 * ((δ + 1 / T) * D p + if ‖p.2‖ ≤ β then D p else 0) +
          c ^ 2 * ((δ + 1 / T) * D p + if ‖p.1 + p.2‖ ≤ β then D p else 0) := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add r1 r2) r3
    refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg c)).trans_eq ?_
    ring
  · rw [integral_const_mul, integral_add' (((hi.const_mul _).add i1).add i2) i3, integral_add' ((hi.const_mul _).add i1) i2, integral_add' (hi.const_mul _) i1,
      integral_const_mul, integral_indicator m1, integral_indicator m2, integral_indicator m3]
    have hT' : 0 ≤ 1 / T := by positivity
    calc _ ≤ c ^ 4 * (3 * (δ + 1 / T) * M + M * β + M * β + M * β) := by gcongr
      _ = _ := by ring

end Phi44Eps.Proofs.LowerConst
