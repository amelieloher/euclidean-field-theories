module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Foundations.Products
import KPZ.Proofs.Strong.TheoremA
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.SHF.Transfer.Basic

/-!
# Comparisons of the growth size used in the proof of Lemma 6.2 of the SHF paper

Source: `paper-shf/sections/06-fluctuations.tex:114` ("`A(T+2) ≤ CA(T)`") and `06:137`
("`log T ≤ CA(T)`"); both from Theorem A of paper 2 (`KPZ.Strong.theoremA`), with
`size = twoEndedGrowthSize` (`Strong.size_eq_twoEndedGrowthSize`).

`growth_bounds`: for `0 < v ≤ 1`, with `A = A_v`:
`A(T+2) ≤ C A(T)` (`T ≥ 2`), `A(T-1/2) ≤ C A(T)` (`T ≥ 3`) and `log T ≤ C A(T)` (`T ≥ 1`).
-/

public section

open MeasureTheory

namespace KPZ.SHF.DiskMassProof

/-- **Growth comparisons** from Theorem A of paper 2. -/
theorem growth_bounds (η : Mollifier) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P → ∀ v : ℝ, 0 < v → v ≤ 1 →
      (∀ T : ℝ, 2 ≤ T → twoEndedGrowthSize η (refCutoff v) v P ξ (T + 2) ≤
        C * twoEndedGrowthSize η (refCutoff v) v P ξ T) ∧
      (∀ T : ℝ, 3 ≤ T → twoEndedGrowthSize η (refCutoff v) v P ξ (T - 1 / 2) ≤
        C * twoEndedGrowthSize η (refCutoff v) v P ξ T) ∧
      (∀ T : ℝ, 1 ≤ T → Real.log T ≤ C * twoEndedGrowthSize η (refCutoff v) v P ξ T) := by
  obtain ⟨δ, C, hδ, hδ4, hC, hA⟩ := Strong.TheoremA.proof η 1 one_pos
  refine ⟨2 * C / δ, ?_, fun Ω _ P _ ξ hξ v hv hv1 => ?_⟩
  · rw [le_div_iff₀ hδ]
    nlinarith
  have hsz : ∀ T, Strong.size η v P ξ T = twoEndedGrowthSize η (refCutoff v) v P ξ T :=
    fun T => Strong.size_eq_twoEndedGrowthSize (η := η) hξ T
  have hpos : ∀ T, 0 < twoEndedGrowthSize η (refCutoff v) v P ξ T := fun T =>
    lt_of_lt_of_le one_pos (Transfer.one_le_twoEndedGrowthSize η _ v P ξ T)
  have h1 : ∀ T, 1 ≤ twoEndedGrowthSize η (refCutoff v) v P ξ T := fun T =>
    Transfer.one_le_twoEndedGrowthSize η _ v P ξ T
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  have hCd : C ≤ 2 * C / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  refine ⟨fun T hT => ?_, fun T hT => ?_, fun T hT => ?_⟩
  · have h := (hA Ω P ξ hξ v hv hv1 T (T + 2) (by linarith) (by linarith)).2
    rw [hsz, hsz, div_le_iff₀ (hpos T)] at h
    have hr : ((T + 2) / T) ^ (1 / 2 - δ) ≤ 2 := by
      have hq : (T + 2) / T ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc ((T + 2) / T) ^ (1 / 2 - δ) ≤ ((T + 2) / T) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le
              (by rw [le_div_iff₀ (by linarith)]; linarith) (by linarith)
        _ ≤ 2 := by rw [Real.rpow_one]; exact hq
    calc twoEndedGrowthSize η (refCutoff v) v P ξ (T + 2)
        ≤ C * ((T + 2) / T) ^ (1 / 2 - δ) * twoEndedGrowthSize η (refCutoff v) v P ξ T := h
      _ ≤ C * 2 * twoEndedGrowthSize η (refCutoff v) v P ξ T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC0.le) (hpos T).le
      _ ≤ 2 * C / δ * twoEndedGrowthSize η (refCutoff v) v P ξ T :=
          mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hδ]; nlinarith) (hpos T).le
  · have h := (hA Ω P ξ hξ v hv hv1 (T - 1 / 2) T (by linarith) (by linarith)).1
    rw [hsz, hsz, le_div_iff₀ (hpos _)] at h
    have hr : 1 ≤ (T / (T - 1 / 2)) ^ δ :=
      Real.one_le_rpow (by rw [le_div_iff₀ (by linarith)]; linarith) hδ.le
    have : twoEndedGrowthSize η (refCutoff v) v P ξ (T - 1 / 2) ≤
        C * twoEndedGrowthSize η (refCutoff v) v P ξ T := by
      have h' : C⁻¹ * twoEndedGrowthSize η (refCutoff v) v P ξ (T - 1 / 2) ≤
          twoEndedGrowthSize η (refCutoff v) v P ξ T := by
        calc C⁻¹ * twoEndedGrowthSize η (refCutoff v) v P ξ (T - 1 / 2)
            ≤ C⁻¹ * (T / (T - 1 / 2)) ^ δ * twoEndedGrowthSize η (refCutoff v) v P ξ (T - 1 / 2) := by
              rw [mul_assoc]
              gcongr
              exact le_mul_of_one_le_left (hpos _).le hr
          _ ≤ _ := h
      rw [inv_mul_le_iff₀ hC0] at h'
      exact h'
    exact this.trans (mul_le_mul_of_nonneg_right hCd (hpos T).le)
  · have h := (hA Ω P ξ hξ v hv hv1 1 T le_rfl hT).1
    rw [hsz, hsz, le_div_iff₀ (hpos _), div_one] at h
    have hlog : Real.log T ≤ T ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
    have hT' : T ^ δ ≤ C * twoEndedGrowthSize η (refCutoff v) v P ξ T := by
      have h2 : C⁻¹ * T ^ δ ≤ twoEndedGrowthSize η (refCutoff v) v P ξ T := by
        calc C⁻¹ * T ^ δ ≤ C⁻¹ * T ^ δ * twoEndedGrowthSize η (refCutoff v) v P ξ 1 :=
              le_mul_of_one_le_right (by positivity) (h1 1)
          _ ≤ _ := h
      rw [inv_mul_le_iff₀ hC0] at h2
      exact h2
    calc Real.log T ≤ T ^ δ / δ := hlog
      _ ≤ C * twoEndedGrowthSize η (refCutoff v) v P ξ T / δ :=
          div_le_div_of_nonneg_right hT' hδ.le
      _ ≤ 2 * C / δ * twoEndedGrowthSize η (refCutoff v) v P ξ T := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
          nlinarith [hpos T]

end KPZ.SHF.DiskMassProof
