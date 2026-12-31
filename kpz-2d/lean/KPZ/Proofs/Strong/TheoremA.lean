module

public import KPZ.Statements.Strong.TheoremA
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units

/-!
# Paper 2, Theorem A, in units of `R_*`

The proof of Theorem A of paper 2 (`paper-strong/sections/01-introduction.tex:118`): the lower
bound is Proposition 5.1 (`SizeGrows.Stmt`, Proposition 9.17 of the original paper) and the upper bound is
Proposition 6.8 (`GrowthUpperBound.Stmt`, Proposition 9.25 of the original paper), both stated for every
`(d, v) ∈ 𝔉_±(Cw)`; in units of `R_*` the parameters lie in `𝔉_±(max V 1)` (`starWindow`).

Two small steps are added.
* `S, T ≥ 1` instead of `≥ 2`: `A(T) = A^∞(max T 2)` (`size_eq_max`), and with `S' = max S 2`,
  `T' = max T 2` one has `(T/S)/2 ≤ T'/S' ≤ T/S` (`ratio_max_bounds`).
* The noise: Propositions 5.1 and 6.8 assume a regular white noise. The proof passes to a regular
  version (`Foundations.regularVersion`); `A` is unchanged (`size_congr`).

Exponents: with `δ₁, c` from Proposition 5.1 and `c⋆ < 1/2, C_u` from Proposition 6.8,
`δ = min(δ₁, (1/2 - max(c⋆,0))/2, 1/8)` and `C = max(max C_u 1, 2/c)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZ.Strong

/-- `(T/S)/2 ≤ T'/S' ≤ T/S` and `1 ≤ T'/S'` for `S' = max S 2`, `T' = max T 2`, `1 ≤ S ≤ T`. -/
theorem ratio_max_bounds {S T : ℝ} (hS : 1 ≤ S) (hST : S ≤ T) :
    1 ≤ max T 2 / max S 2 ∧ max T 2 / max S 2 ≤ T / S ∧ T / S ≤ 2 * (max T 2 / max S 2) := by
  have hS0 : 0 < S := by linarith
  have hS' : 0 < max S 2 := lt_of_lt_of_le two_pos (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [one_le_div hS']
    exact max_le_max hST le_rfl
  · rw [div_le_div_iff₀ hS' hS0]
    rcases le_total T 2 with hT | hT
    · rw [max_eq_right hT, max_eq_right (hST.trans hT)]
      linarith
    · rw [max_eq_left hT]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  · rw [mul_div_assoc', div_le_div_iff₀ hS0 hS']
    have h2S : max S 2 ≤ 2 * S := max_le (by linarith) (by linarith)
    calc T * max S 2 ≤ max T 2 * (2 * S) :=
          mul_le_mul (le_max_left _ _) h2S hS'.le (by positivity)
      _ = 2 * max T 2 * S := by ring

/-- The real-variable step: bounds of the ratio `a(T')/a(S')` for `2 ≤ S' ≤ T'` give the bounds of
Theorem A for `a(max T 2)/a(max S 2)` with `1 ≤ S ≤ T`. -/
theorem ratio_bounds_of {a : ℝ → ℝ} {δ₁ c cs Cu : ℝ} (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1)
    (hc : 0 < c)
    (hlow : ∀ S T : ℝ, 2 ≤ S → S ≤ T → c * (T / S) ^ δ₁ ≤ a T / a S)
    (hupp : ∀ S T : ℝ, 2 ≤ S → S ≤ T → a T / a S ≤ Cu * (T / S) ^ cs)
    {δ : ℝ} (hδ : δ ≤ δ₁) (hδcs : max cs 0 ≤ 1 / 2 - δ)
    {S T : ℝ} (hS : 1 ≤ S) (hST : S ≤ T) :
    (max (max Cu 1) (2 / c))⁻¹ * (T / S) ^ δ ≤ a (max T 2) / a (max S 2) ∧
      a (max T 2) / a (max S 2) ≤ max (max Cu 1) (2 / c) * (T / S) ^ (1 / 2 - δ) := by
  obtain ⟨hR'1, hR'R, hRR'⟩ := ratio_max_bounds hS hST
  set R := T / S
  set R' := max T 2 / max S 2
  have hR1 : 1 ≤ R := hR'1.trans hR'R
  have hS2 : 2 ≤ max S 2 := le_max_right _ _
  have hST' : max S 2 ≤ max T 2 := max_le_max hST le_rfl
  set C := max (max Cu 1) (2 / c)
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC0 : 0 < C := by linarith
  constructor
  · have h1 : R ^ δ ≤ R ^ δ₁ := Real.rpow_le_rpow_of_exponent_le hR1 hδ
    have h2 : R ^ δ₁ ≤ 2 * R' ^ δ₁ := by
      calc R ^ δ₁ ≤ (2 * R') ^ δ₁ := Real.rpow_le_rpow (by linarith) hRR' hδ₁.le
        _ = 2 ^ δ₁ * R' ^ δ₁ := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 * R' ^ δ₁ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ₁1
    have h3 : C⁻¹ * 2 ≤ c := by
      rw [inv_mul_le_iff₀ hC0]
      have : 2 / c ≤ C := le_max_right _ _
      rw [div_le_iff₀ hc] at this
      linarith
    calc C⁻¹ * R ^ δ ≤ C⁻¹ * (2 * R' ^ δ₁) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hC0.le)
      _ = (C⁻¹ * 2) * R' ^ δ₁ := by ring
      _ ≤ c * R' ^ δ₁ := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := hlow _ _ hS2 hST'
  · have hcs : 0 ≤ max cs 0 := le_max_right _ _
    calc a (max T 2) / a (max S 2) ≤ Cu * R' ^ cs := hupp _ _ hS2 hST'
      _ ≤ C * R' ^ max cs 0 := by
          apply mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
            (Real.rpow_le_rpow_of_exponent_le hR'1 (le_max_left _ _))
            (Real.rpow_nonneg (by linarith) _) hC0.le
      _ ≤ C * R ^ max cs 0 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hR'R hcs) hC0.le
      _ ≤ C * R ^ (1 / 2 - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 hδcs) hC0.le

/-- **Theorem A of paper 2**, in units of `R_*`, for every `0 < v ≤ V`. -/
theorem TheoremA.proof : TheoremA.Stmt := by
  intro η V hV
  have hCw : 1 ≤ max V 1 := le_max_right _ _
  obtain ⟨δ₁, c, _C, hδ₁, hδ₁1, hc, -, hlow⟩ := sizeGrows η (max V 1) hCw
  obtain ⟨cs, Cu, hcs, hupp⟩ := growthUpperBound η (max V 1) hCw
  set δ := min (min δ₁ ((1 / 2 - max cs 0) / 2)) (1 / 8)
  have hcs' : max cs 0 < 1 / 2 := max_lt hcs (by norm_num)
  have hδpos : 0 < δ := lt_min (lt_min hδ₁ (by linarith)) (by norm_num)
  have hδ18 : δ ≤ 1 / 8 := min_le_right _ _
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδcs : max cs 0 ≤ 1 / 2 - δ := by
    have : δ ≤ (1 / 2 - max cs 0) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, max (max Cu 1) (2 / c), hδpos, by linarith,
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ ξ hξ v hv hvV S T hS hST
  obtain ⟨ξr, hξr, -⟩ := Foundations.regularVersion ⊤ Ω P ξ hξ
  have hw := (starWindow V v hv hvV).2.1
  rw [size_congr hv.le hξ hξr.toIsWhiteNoise T, size_congr hv.le hξ hξr.toIsWhiteNoise S,
    size_eq_max hξr.toIsWhiteNoise, size_eq_max hξr.toIsWhiteNoise]
  exact ratio_bounds_of hδ₁ (by linarith) hc
    (fun S T hS hST => (hlow Ω P ξr hξr _ v hw S T hS hST).1)
    (fun S T hS hST => hupp Ω P ξr hξr _ v hw S T hS hST) hδδ₁ hδcs hS hST

end KPZ.Strong
