module

public import KPZ.Statements.Sec09b.Drop
public import KPZ.Statements.Sec08.Disk
public import KPZ.Statements.Sec09a.Lower
public import KPZ.Statements.Foundations

/-!
# Assembly of Theorem A(ii)

This file follows the proof of Proposition 9.25 ("Together with Proposition 9.17 this proves
Theorem A(ii)"), Section 9.1 (`𝔖(u_⋆) ⊆ 𝔉_±(C₀)`), Proposition 5.4 and Section 2.3
(`d = ε/R_e = exitCutoff`).

`exitCutoff_twoSidedWindow` derives the inclusion `𝔖(u_⋆) ⊆ 𝔉_±(C₀)` from Proposition 5.4: with
`d = exitCutoff η v u_⋆ = exp(2π/u_⋆ - 2π/𝔞(v))`,
`(2π)⁻¹ log(1/d) = 1/𝔞(v) - 1/u_⋆`, so `d ≤ 1` iff `𝔞(v) ≤ u_⋆`, and
`1/v - (2π)⁻¹ log(1/d) = (1/v - 1/𝔞(v)) + 1/u_⋆ ∈ [1/u_⋆, C + 1/u_⋆]` by `v ≤ 𝔞(v) ≤ v + Cv²`.

`theoremA_ii_of_statements` proves the exact statement of `KPZ.theoremA_ii`
(`Frozen/TheoremAii.lean`) from Proposition 5.4 (`DiskProblem.Stmt`), Proposition 9.17
(`SizeGrows.Stmt`, `Sec09a/Lower.lean`), Proposition 9.25 (`GrowthUpperBound.Stmt`) and the
`Foundations.GrowthSizeWellDefined` (`A` of Theorem A is `twoEndedGrowthSize` at `d = exitCutoff`,
and depends only on the law of the noise) and `RegularVersion`.

The noise. Theorem A(ii) is stated for every white noise (`IsWhiteNoise`), since `A` depends only on
the law; Propositions 9.17 and 9.25 are stated for regular white noises (`IsRegularWhiteNoise`),
as all statements of Sections 8 and 9. The proof passes once to a regular version `ξ'` of `ξ`
on the same probability space (`RegularVersion`); both are white noises, so they have the same
`A` (first part of `GrowthSizeWellDefined`), and the bounds of Propositions 9.17 and 9.25 for `ξ'`
are the bounds for `ξ`. The constants are chosen before the noise and do not change. Constants:
`u₀ = 1` (any `u⋆ > 0` works); `v₀` and `C₀` from `exitCutoff_twoSidedWindow`;
`δ' = min(δ, 1/4)`, `c⋆' = max(c⋆, 1/4)`
(so `0 < δ' ≤ c⋆' < 1/2`; the exponents only move in the safe direction since `T/S ≥ 1`);
`C = max(1, C_upper, c_lower⁻¹)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZ

/-- `(2π)⁻¹ log(1/d) = 1/𝔞(v) - 1/u_⋆` for `d = exitCutoff η v u_⋆`. -/
theorem log_inv_exitCutoff (η : Mollifier) (v uStar : ℝ) (ha : cutoffCoupling η v ≠ 0)
    (hu : uStar ≠ 0) :
    (2 * Real.pi)⁻¹ * Real.log (1 / exitCutoff η v uStar) =
      1 / cutoffCoupling η v - 1 / uStar := by
  unfold exitCutoff
  rw [one_div (Real.exp _), ← Real.exp_neg, Real.log_exp]
  field_simp
  ring

/-- **`𝔖(u_⋆) ⊆ 𝔉_±(C₀)`** (Section 9.1), from the bounds `v ≤ 𝔞(v) ≤ v + Cv²` of Proposition 5.4:
for `0 < v ≤ v₀` the pair `(exitCutoff η v u_⋆, v)` lies in `𝔉_±(C₀)`, with `v₀` and `C₀` depending
on `u_⋆` and the constants of Proposition 5.4. -/
theorem exitCutoff_twoSidedWindow (η : Mollifier) (v₁ C uStar : ℝ) (hv₁ : 0 < v₁) (hC : 0 ≤ C)
    (hu : 0 < uStar)
    (ha : ∀ v ∈ Set.Icc 0 v₁, v ≤ cutoffCoupling η v ∧ cutoffCoupling η v ≤ v + C * v ^ 2) :
    ∃ v₀ C₀ : ℝ, 0 < v₀ ∧ 1 ≤ C₀ ∧ ∀ v : ℝ, 0 < v → v ≤ v₀ →
      TwoSidedWindow C₀ (exitCutoff η v uStar) v := by
  refine ⟨min v₁ (min (uStar / 2) (1 / (C + 1))), max 1 (C + 1 / uStar), ?_, le_max_left _ _, ?_⟩
  · exact lt_min hv₁ (lt_min (half_pos hu) (by positivity))
  intro v hv hv₀
  have hvv₁ : v ≤ v₁ := hv₀.trans (min_le_left _ _)
  have hvu : v ≤ uStar / 2 := hv₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hvC : v ≤ 1 / (C + 1) := hv₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hlo, hhi⟩ := ha v ⟨hv.le, hvv₁⟩
  have hapos : 0 < cutoffCoupling η v := hv.trans_le hlo
  have hCv : C * v ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hvC
    nlinarith
  have hau : cutoffCoupling η v ≤ uStar := by
    have : v + C * v ^ 2 ≤ 2 * v := by nlinarith
    linarith
  have hlog := log_inv_exitCutoff η v uStar hapos.ne' hu.ne'
  -- `1/v - 1/𝔞(v) ∈ [0, C]`
  have hd0 : 0 ≤ 1 / v - 1 / cutoffCoupling η v := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hv hlo
  have hdC : 1 / v - 1 / cutoffCoupling η v ≤ C := by
    rw [div_sub_div _ _ hv.ne' hapos.ne', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨Real.exp_pos _, ?_, hv, ?_, ?_⟩
  · unfold exitCutoff
    rw [Real.exp_le_one_iff, sub_nonpos]
    exact div_le_div_of_nonneg_left (by positivity) hapos hau
  · refine hv₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_)) |>.trans
      (le_max_left _ _)
    rw [div_le_one (by positivity)]
    linarith
  · rw [hlog, abs_le]
    have hu' : 0 < 1 / uStar := by positivity
    constructor <;> [skip; apply le_max_of_le_right] <;> linarith [le_max_left 1 (C + 1 / uStar)]

/-- **Assembly of Theorem A(ii)** (the proof of Proposition 9.25): the statement of
`KPZ.theoremA_ii`, from Proposition 5.4, Proposition 9.17, Proposition 9.25 and the background
theorems `Foundations.GrowthSizeWellDefined` and `Foundations.RegularVersion` (the passage from a
white noise to a regular version). -/
theorem theoremA_ii_of_statements (h₁ : DiskProblem.Stmt) (h₂ : SizeGrows.Stmt)
    (h₃ : GrowthUpperBound.Stmt) (h₄ : Foundations.GrowthSizeWellDefined.Stmt)
    (hreg : Foundations.RegularVersion.Stmt) :
    ∀ η : Mollifier, ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
        ∃ v₀ : ℝ, 0 < v₀ ∧
          ∃ δ cStar : ℝ, 0 < δ ∧ δ ≤ cStar ∧ cStar < 1 / 2 ∧
            ∃ C : ℝ, 1 ≤ C ∧
              ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
                (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
              ∀ v : ℝ, 0 < v → v ≤ v₀ →
              ∀ S T : ℝ, 2 ≤ S → S ≤ T →
                C⁻¹ * (T / S) ^ δ ≤ growthSize η v uStar P ξ T / growthSize η v uStar P ξ S ∧
                growthSize η v uStar P ξ T / growthSize η v uStar P ξ S ≤
                  C * (T / S) ^ cStar := by
  intro η
  obtain ⟨v₁, Cd, hv₁, hCd, -, -, -, hbd, -⟩ := h₁ η
  refine ⟨1, one_pos, fun uStar hu _ => ?_⟩
  obtain ⟨v₀, C₀, hv₀, hC₀, hwin⟩ := exitCutoff_twoSidedWindow η v₁ Cd uStar hv₁ hCd hu hbd
  obtain ⟨δ, c, _C, hδ, -, hc, -, hlow⟩ := h₂ η C₀ hC₀
  obtain ⟨cs, Cu, hcs, hup⟩ := h₃ η C₀ hC₀
  refine ⟨v₀, hv₀, min δ (1 / 4), max cs (1 / 4), lt_min hδ (by norm_num),
    (min_le_right _ _).trans (le_max_right _ _), max_lt hcs (by norm_num),
    max 1 (max Cu c⁻¹), le_max_left _ _, ?_⟩
  intro Ω _ P _ ξ hξ v hv hvv₀ S T hS hST
  have hw := hwin v hv hvv₀
  have hT : 2 ≤ T := hS.trans hST
  obtain ⟨ξr, hξr, -⟩ := hreg ⊤ Ω P ξ hξ
  have hA := h₄ η v uStar hv hu
  rw [hA.1 Ω P ξ hξ Ω P ξr hξr.toIsWhiteNoise T, hA.1 Ω P ξ hξ Ω P ξr hξr.toIsWhiteNoise S,
    hA.2 Ω P ξr hξr.toIsWhiteNoise T hT, hA.2 Ω P ξr hξr.toIsWhiteNoise S hS]
  have hR : 1 ≤ T / S := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hl := (hlow Ω P ξr hξr _ v hw S T hS hST).1
  have hu' := hup Ω P ξr hξr _ v hw S T hS hST
  constructor
  · calc (max 1 (max Cu c⁻¹))⁻¹ * (T / S) ^ min δ (1 / 4) ≤ c * (T / S) ^ δ := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _))
            (by positivity) hc.le
          rw [inv_le_comm₀ (by positivity) hc]
          exact (le_max_right _ _).trans (le_max_right _ _)
      _ ≤ _ := hl
  · calc _ ≤ Cu * (T / S) ^ cs := hu'
      _ ≤ max 1 (max Cu c⁻¹) * (T / S) ^ max cs (1 / 4) :=
          mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
            (Real.rpow_le_rpow_of_exponent_le hR (le_max_left _ _)) (by positivity)
            (by positivity)

end KPZ
