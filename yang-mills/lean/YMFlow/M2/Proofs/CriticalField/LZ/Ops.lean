module

public import YMFlow.M2.Proofs.CriticalField.LZ.Kc

/-!
# l.criticalfield, helper: resolvents under perturbation, to second order

In a complete normed algebra: a small perturbation `A'` of `A` keeps `z` in the resolvent set with a doubled
bound (`res_pert`, Neumann series), and for `A' - A = σA₁ + σ²A₂ + E`, `‖E‖ ≤ L|σ|³`, the resolvent of `A'` is
`R + σRA₁R + σ²(RA₂R + RA₁RA₁R)` up to `K|σ|³` (`res_expand_le`; the second resolvent identity three times).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

section Alg

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄]

/-- **Perturbation of a resolvent.** -/
theorem res_pert (h1 : ‖(1 : 𝔄)‖ ≤ 1) {A A' : 𝔄} {z : ℂ} {B : ℝ} (hz : z ∈ resolventSet ℂ A)
    (hB : ‖resolvent A z‖ ≤ B) (hD : ‖A' - A‖ * B ≤ 1 / 2) :
    z ∈ resolventSet ℂ A' ∧ ‖resolvent A' z‖ ≤ 2 * B := by
  set a := algebraMap ℂ 𝔄 z - A
  set R := resolvent A z
  have haR : a * R = 1 := Ring.mul_inverse_cancel _ hz
  have hRa : R * a = 1 := Ring.inverse_mul_cancel _ hz
  set D := A' - A
  set x := R * D
  have hx : ‖x‖ ≤ 1 / 2 := by
    calc ‖x‖ ≤ ‖R‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ B * ‖D‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      _ = ‖D‖ * B := mul_comm _ _
      _ ≤ 1 / 2 := hD
  have hx1 : ‖x‖ < 1 := by linarith
  set S := ∑' n : ℕ, x ^ n
  have hS1 : S * (1 - x) = 1 := geom_series_mul_neg x hx1
  have hS2 : (1 - x) * S = 1 := mul_neg_geom_series x hx1
  have ha' : algebraMap ℂ 𝔄 z - A' = a * (1 - x) := by
    simp only [x, a, D, mul_sub, mul_one, ← mul_assoc, haR, one_mul]
    abel
  have hT1 : S * R * (algebraMap ℂ 𝔄 z - A') = 1 := by
    rw [ha', ← mul_assoc, mul_assoc S R a, hRa, mul_one, hS1]
  have hT2 : (algebraMap ℂ 𝔄 z - A') * (S * R) = 1 := by
    rw [ha', mul_assoc, ← mul_assoc (1 - x) S R, hS2, one_mul, haR]
  have hU : IsUnit (algebraMap ℂ 𝔄 z - A') := ⟨⟨_, S * R, hT2, hT1⟩, rfl⟩
  have hres : resolvent A' z = S * R :=
    Ring.inverse_unit (⟨_, S * R, hT2, hT1⟩ : 𝔄ˣ)
  refine ⟨hU, ?_⟩
  rw [hres]
  have hSn : ‖S‖ ≤ 2 := by
    refine (tsum_geometric_le_of_norm_lt_one x hx1).trans ?_
    have : (1 - ‖x‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  calc ‖S * R‖ ≤ ‖S‖ * ‖R‖ := norm_mul_le _ _
    _ ≤ 2 * B := mul_le_mul hSn hB (norm_nonneg _) (by norm_num)

omit [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] in
/-- The second resolvent identity, three times. -/
theorem res_iter {X R a a' D : 𝔄} (hX : X * a' = 1) (hR : a * R = 1) (ha : a = a' + D) :
    X = R + R * D * R + R * D * R * D * R + X * D * R * D * R * D * R := by
  have h0 : X = R + X * D * R := by
    have : X * a * R = X := by rw [mul_assoc, hR, mul_one]
    calc X = X * a * R := this.symm
      _ = X * (a' + D) * R := by rw [ha]
      _ = (X * a') * R + X * D * R := by noncomm_ring
      _ = R + X * D * R := by rw [hX, one_mul]
  have h1 : X * D * R = R * D * R + X * D * R * D * R := by
    conv_lhs => rw [h0]
    noncomm_ring
  have h2 : X * D * R * D * R = R * D * R * D * R + X * D * R * D * R * D * R := by
    conv_lhs => rw [h0]
    noncomm_ring
  calc X = R + X * D * R := h0
    _ = R + (R * D * R + (R * D * R * D * R + X * D * R * D * R * D * R)) := by conv_lhs => rw [h1, h2]
    _ = _ := by abel

/-- The expansion of the resolvent to second order. -/
def resP (R A₁ A₂ : 𝔄) (σ : ℂ) : 𝔄 := R + σ • (R * (A₁ * R)) + σ ^ 2 • (R * (A₂ * R) + R * (A₁ * (R * (A₁ * R))))

omit [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] in
theorem norm_mul3_le (a b c : 𝔄) : ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

omit [CompleteSpace 𝔄] in
/-- **The resolvent to second order.** -/
theorem res_expand_le {X R a a' A₁ A₂ E : 𝔄} {σ : ℂ} {B L : ℝ} (hX : X * a' = 1) (hR : a * R = 1)
    (ha : a = a' + (σ • A₁ + σ ^ 2 • A₂ + E)) (hRB : ‖R‖ ≤ B) (hXB : ‖X‖ ≤ 2 * B) (hσ : ‖σ‖ ≤ 1)
    (hA₁ : ‖A₁‖ ≤ L) (hA₂ : ‖A₂‖ ≤ L) (hE : ‖E‖ ≤ L * ‖σ‖ ^ 3) :
    ‖X - resP R A₁ A₂ σ‖ ≤ (B ^ 2 * L + 2 * B ^ 3 * (3 * L) ^ 2 + 2 * B ^ 4 * (3 * L) ^ 3) * ‖σ‖ ^ 3 := by
  set D := σ • A₁ + σ ^ 2 • A₂ + E
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hRB
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hA₁
  have hs0 : 0 ≤ ‖σ‖ := norm_nonneg _
  have hs2 : ‖σ‖ ^ 2 ≤ ‖σ‖ := by nlinarith
  have hs3 : ‖σ‖ ^ 3 ≤ ‖σ‖ ^ 2 := by nlinarith
  have hD1 : ‖D - σ • A₁‖ ≤ 2 * L * ‖σ‖ ^ 2 := by
    have : D - σ • A₁ = σ ^ 2 • A₂ + E := by simp only [D]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_pow]
    nlinarith [mul_le_mul_of_nonneg_left hA₂ (pow_nonneg hs0 2)]
  have hD : ‖D‖ ≤ 3 * L * ‖σ‖ := by
    have : D = σ • A₁ + (D - σ • A₁) := by abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    nlinarith [mul_le_mul_of_nonneg_left hA₁ hs0]
  have hit := res_iter hX hR ha
  have hA : R * D * R = σ • (R * (A₁ * R)) + σ ^ 2 • (R * (A₂ * R)) + R * E * R := by
    simp only [D, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have hB : R * D * R * D * R = σ ^ 2 • (R * (A₁ * (R * (A₁ * R)))) +
      (R * (D - σ • A₁) * R * D * R + σ • (R * A₁ * R * (D - σ • A₁) * R)) := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_smul, pow_two]
    abel
  have key : X - resP R A₁ A₂ σ = R * E * R + (R * (D - σ • A₁) * R * D * R +
      σ • (R * A₁ * R * (D - σ • A₁) * R)) + X * D * R * D * R * D * R := by
    conv_lhs => rw [hit, hB, hA]
    unfold resP
    rw [smul_add]
    abel
  rw [key]
  have t1 : ‖R * E * R‖ ≤ B ^ 2 * L * ‖σ‖ ^ 3 := by
    refine (norm_mul3_le _ _ _).trans ?_
    calc ‖R‖ * ‖E‖ * ‖R‖ ≤ B * (L * ‖σ‖ ^ 3) * B := by gcongr
      _ = _ := by ring
  have t2 : ‖R * (D - σ • A₁) * R * D * R‖ ≤ B ^ 3 * (3 * L) ^ 2 * ‖σ‖ ^ 3 := by
    have e : R * (D - σ • A₁) * R * D * R = (R * (D - σ • A₁) * R) * D * R := rfl
    rw [e]
    refine (norm_mul3_le _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mul3_le _ _ _) (norm_nonneg _))
      (norm_nonneg _)).trans ?_
    calc ‖R‖ * ‖D - σ • A₁‖ * ‖R‖ * ‖D‖ * ‖R‖ ≤ B * (2 * L * ‖σ‖ ^ 2) * B * (3 * L * ‖σ‖) * B := by gcongr
      _ ≤ B ^ 3 * (3 * L) ^ 2 * ‖σ‖ ^ 3 := by
        have : 0 ≤ B ^ 3 * L ^ 2 * ‖σ‖ ^ 3 := by positivity
        nlinarith
  have t3 : ‖σ • (R * A₁ * R * (D - σ • A₁) * R)‖ ≤ B ^ 3 * (3 * L) ^ 2 * ‖σ‖ ^ 3 := by
    rw [norm_smul]
    have e : R * A₁ * R * (D - σ • A₁) * R = (R * A₁ * R) * (D - σ • A₁) * R := rfl
    rw [e]
    have h3 := norm_mul3_le (R * A₁ * R) (D - σ • A₁) R
    have h4 := norm_mul3_le R A₁ R
    calc ‖σ‖ * ‖R * A₁ * R * (D - σ • A₁) * R‖ ≤ ‖σ‖ * (‖R‖ * ‖A₁‖ * ‖R‖ * ‖D - σ • A₁‖ * ‖R‖) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hs0
          gcongr
      _ ≤ ‖σ‖ * (B * L * B * (2 * L * ‖σ‖ ^ 2) * B) := by gcongr
      _ ≤ B ^ 3 * (3 * L) ^ 2 * ‖σ‖ ^ 3 := by
        have : 0 ≤ B ^ 3 * L ^ 2 * ‖σ‖ ^ 3 := by positivity
        nlinarith
  have t4 : ‖X * D * R * D * R * D * R‖ ≤ 2 * B ^ 4 * (3 * L) ^ 3 * ‖σ‖ ^ 3 := by
    have n1 : ∀ u v : 𝔄, ‖u * v‖ ≤ ‖u‖ * ‖v‖ := norm_mul_le
    have : ‖X * D * R * D * R * D * R‖ ≤ ‖X‖ * ‖D‖ * ‖R‖ * ‖D‖ * ‖R‖ * ‖D‖ * ‖R‖ := by
      refine (n1 _ _).trans (mul_le_mul_of_nonneg_right ((n1 _ _).trans (mul_le_mul_of_nonneg_right
        ((n1 _ _).trans (mul_le_mul_of_nonneg_right ((n1 _ _).trans (mul_le_mul_of_nonneg_right
        ((n1 _ _).trans (mul_le_mul_of_nonneg_right (n1 _ _) (norm_nonneg _))) (norm_nonneg _)))
        (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
    refine this.trans ?_
    calc ‖X‖ * ‖D‖ * ‖R‖ * ‖D‖ * ‖R‖ * ‖D‖ * ‖R‖
        ≤ (2 * B) * (3 * L * ‖σ‖) * B * (3 * L * ‖σ‖) * B * (3 * L * ‖σ‖) * B := by gcongr
      _ = 2 * B ^ 4 * (3 * L) ^ 3 * ‖σ‖ ^ 3 := by ring
  calc ‖R * E * R + (R * (D - σ • A₁) * R * D * R + σ • (R * A₁ * R * (D - σ • A₁) * R)) +
        X * D * R * D * R * D * R‖
      ≤ ‖R * E * R‖ + (‖R * (D - σ • A₁) * R * D * R‖ + ‖σ • (R * A₁ * R * (D - σ • A₁) * R)‖) +
          ‖X * D * R * D * R * D * R‖ :=
        (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
          (add_le_add_right (norm_add_le _ _) _)) _) |>.trans (le_of_eq (by ring))
    _ ≤ _ := by nlinarith

end Alg

end YMFlow.M2.Proofs.CriticalField
