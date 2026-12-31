module

public import YMFlow.M1.Defs.Event
import YMFlow.Lib.Misc.Misc04

/-!
# PolyZero, helper: the norm `‖·‖_{1,𝒰}`

It is subadditive (also for functions which are not known to be Borel: a lintegral is that of a Borel
majorant), monotone, and a function bounded on `𝒰` by `c` has norm at most `c`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

theorem lintegral_sum_le_gen {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ :=
  lintegral_finsetSum s hf

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem norm1U_sum_le {ι : Type*} (s : Finset ι) (Z : ι → Field (Torus (F.side (m + 1))) (SU N) → ℝ)
    (hZ : ∀ i ∈ s, Measurable (Z i)) :
    S.norm1U (fun V => ∑ i ∈ s, Z i V) ≤ ∑ i ∈ s, S.norm1U (Z i) := by
  unfold EventSetting.norm1U
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  calc ∫⁻ V in S.𝒰, ‖∑ i ∈ s, Z i V‖ₑ ∂(F.law (m + 1) hm1)
      ≤ ∫⁻ V in S.𝒰, ∑ i ∈ s, ‖Z i V‖ₑ ∂(F.law (m + 1) hm1) :=
        lintegral_mono fun V => enorm_sum_le _ _
    _ = _ := lintegral_sum_le_gen _ _ _ fun i hi => (hZ i hi).enorm

theorem norm1U_add_le (Z₁ Z₂ : Field (Torus (F.side (m + 1))) (SU N) → ℝ) (h₁ : Measurable Z₁) :
    S.norm1U (fun V => Z₁ V + Z₂ V) ≤ S.norm1U Z₁ + S.norm1U Z₂ := by
  unfold EventSetting.norm1U
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  calc ∫⁻ V in S.𝒰, ‖Z₁ V + Z₂ V‖ₑ ∂(F.law (m + 1) hm1)
      ≤ ∫⁻ V in S.𝒰, (‖Z₁ V‖ₑ + ‖Z₂ V‖ₑ) ∂(F.law (m + 1) hm1) :=
        lintegral_mono fun V => enorm_add_le _ _
    _ = _ := lintegral_add_left h₁.enorm _

theorem norm1U_mono {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E']
    (Z : Field (Torus (F.side (m + 1))) (SU N) → E) (W : Field (Torus (F.side (m + 1))) (SU N) → E')
    (c : ℝ) (h : ∀ V ∈ S.𝒰, ‖Z V‖ ≤ c * ‖W V‖) :
    S.norm1U Z ≤ ENNReal.ofReal c * S.norm1U W := by
  have key : ∫⁻ V in S.𝒰, ‖Z V‖ₑ ∂(F.law (m + 1) hm1) ≤
      ENNReal.ofReal c * ∫⁻ V in S.𝒰, ‖W V‖ₑ ∂(F.law (m + 1) hm1) := by
    calc ∫⁻ V in S.𝒰, ‖Z V‖ₑ ∂(F.law (m + 1) hm1)
        ≤ ∫⁻ V in S.𝒰, ENNReal.ofReal c * ‖W V‖ₑ ∂(F.law (m + 1) hm1) :=
          setLIntegral_mono' S.𝒰_meas fun V hV => by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul'] 
            · exact ENNReal.ofReal_le_ofReal (h V hV)
            · exact norm_nonneg _
      _ = ENNReal.ofReal c * ∫⁻ V in S.𝒰, ‖W V‖ₑ ∂(F.law (m + 1) hm1) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  unfold EventSetting.norm1U
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  gcongr

theorem norm1U_le_const {E : Type} [NormedAddCommGroup E]
    (Z : Field (Torus (F.side (m + 1))) (SU N) → E) (c : ℝ) (h : ∀ V ∈ S.𝒰, ‖Z V‖ ≤ c) :
    S.norm1U Z ≤ ENNReal.ofReal c := by
  unfold EventSetting.norm1U
  rw [ENNReal.div_le_iff (Lib.Misc.law_ne_zero S) (Lib.Misc.law_ne_top S)]
  calc ∫⁻ V in S.𝒰, ‖Z V‖ₑ ∂(F.law (m + 1) hm1)
      ≤ ∫⁻ V in S.𝒰, ENNReal.ofReal c ∂(F.law (m + 1) hm1) :=
        setLIntegral_mono' S.𝒰_meas fun V hV => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h V hV)
    _ = ENNReal.ofReal c * F.law (m + 1) hm1 S.𝒰 := by simp

end YMFlow.M1.PolyZero
