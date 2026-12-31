module

public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moment iteration for a removal

The lower-integral form of the iteration in Step 3 of the proof of Lemma 8.5.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Removal

private theorem absorb_lower_power {q m : ℝ} (hq : 0 ≤ q) (hqm : q < m)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ x : ℝ≥0∞, C * x ^ q ≤ K + 2⁻¹ * x ^ m := by
  let R : ℝ≥0∞ := ((2 : ℝ≥0∞) * C + 1) ^ (m - q)⁻¹
  have hp : 0 < m - q := sub_pos.2 hqm
  have hR : R ^ (m - q) = 2 * C + 1 := by
    dsimp [R]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have hRt : R ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hC, by simp⟩
  refine ⟨C * R ^ q, ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hq hRt), ?_⟩
  intro x
  by_cases hx : x ≤ R
  · exact (mul_le_mul_right (ENNReal.rpow_le_rpow hx hq) C).trans le_self_add
  · have hb : (2 : ℝ≥0∞) * C ≤ x ^ (m - q) :=
      le_self_add.trans (hR ▸ ENNReal.rpow_le_rpow (le_of_not_ge hx) hp.le)
    have hC' : C ≤ (2 : ℝ≥0∞)⁻¹ * x ^ (m - q) := by
      have hh := mul_le_mul_right hb ((2 : ℝ≥0∞)⁻¹)
      rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hh
    calc
      C * x ^ q ≤ ((2 : ℝ≥0∞)⁻¹ * x ^ (m - q)) * x ^ q := mul_le_mul_left hC' _
      _ = (2 : ℝ≥0∞)⁻¹ * x ^ m := by
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hp.le hq, sub_add_cancel]
      _ ≤ C * R ^ q + (2 : ℝ≥0∞)⁻¹ * x ^ m := le_add_self

/-- Iterate the conditional estimate of Step 3 of the proof of Lemma 8.5 on every event of the
initial σ-algebra. The recurrence already integrates over such events, so the bound is independent
of the number of doubling steps. -/
public theorem ratio_iterate {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {q m : ℝ} (hq : 0 ≤ q) (hqm : q < m) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
      (𝓗 : MeasurableSpace Ω) (_h𝓗 : 𝓗 ≤ mΩ) (J : ℕ → Ω → ℝ≥0∞),
      (∀ i, Measurable[mΩ] (J i)) → (∀ᵐ ω ∂P, J 0 ω = 2) →
      (∀ i B, MeasurableSet[𝓗] B →
        (∫⁻ ω in B, J (i + 1) ω ^ m ∂P) ≤ ∫⁻ ω in B, C * J i ω ^ q ∂P) →
      ∀ i B, MeasurableSet[𝓗] B →
        (∫⁻ ω in B, J i ω ^ m ∂P) ≤ ((2 : ℝ≥0∞) ^ m + 2 * K) * P B := by
  obtain ⟨K, hKt, hK⟩ := absorb_lower_power hq hqm hC
  refine ⟨K, hKt, ?_⟩
  intro Ω mΩ P 𝓗 h𝓗 J hJ hinit hstep i B hB
  have hBm : MeasurableSet[mΩ] B := h𝓗 B hB
  have htwo : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  induction i with
  | zero =>
    rw [lintegral_congr_ae ((ae_restrict_of_ae hinit).mono
      (fun ω hω => congrArg (fun x : ℝ≥0∞ => x ^ m) hω)), setLIntegral_const]
    exact mul_le_mul_left (le_self_add (a := (2 : ℝ≥0∞) ^ m) (b := 2 * K)) _
  | succ i ih =>
    refine (hstep i B hB).trans ((lintegral_mono fun ω => hK (J i ω)).trans ?_)
    rw [lintegral_add_left measurable_const, setLIntegral_const,
      lintegral_const_mul (μ := P.restrict B) (2 : ℝ≥0∞)⁻¹ ((hJ i).pow_const m)]
    calc
      K * P B + (2 : ℝ≥0∞)⁻¹ * (∫⁻ ω in B, J i ω ^ m ∂P) ≤
          K * P B + (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ m + 2 * K) * P B) :=
        add_le_add_right (mul_le_mul_right ih _) _
      _ ≤ ((2 : ℝ≥0∞) ^ m + 2 * K) * P B := by
        rw [← mul_assoc, ← add_mul, mul_add, ← mul_assoc, htwo, one_mul, add_comm K, add_assoc,
          ← two_mul]
        exact mul_le_mul_left (add_le_add_left
          (mul_le_of_le_one_left' (show (2 : ℝ≥0∞)⁻¹ ≤ 1 by norm_num)) _) _

end KPZ.Removal
