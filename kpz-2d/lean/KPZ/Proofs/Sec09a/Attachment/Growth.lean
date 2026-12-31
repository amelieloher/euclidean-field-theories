module

public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec09a.Deficit

/-!
# Short attachments: the growth bound `Â(j) ≤ C j^{3/5}`

Auxiliary lemmas of the proof of Lemma 9.7: Lemmas 9.3 and 8.6 give `B_N ≤ CN^{3/5}`. From the
rough bounds (`RoughBounds.Stmt`, `p = 2`)
the size `A(t)` is at most `1 + C√t`; from the deficit bound `𝖣(t) ≤ Ct^{3/5}` the same holds for
`Â(t)`, and for `Â*(N) + log N`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

namespace AttachGrowth

private lemma sqrt_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm (fun ω => f ω - ∫ ω', f ω' ∂μ) (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal K) :
    Real.sqrt (variance f μ) ≤ K := by
  have hne : eLpNorm (fun ω => f ω - ∫ ω', f ω' ∂μ) 2 μ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa using h)
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top hne
  have h2 : evariance f μ = eLpNorm (fun ω => f ω - ∫ ω', f ω' ∂μ) 2 μ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm]
    rw [← ENNReal.rpow_mul]
    simp [evariance]
  have h3 : evariance f μ ≤ ENNReal.ofReal (K ^ 2) := by
    rw [h2]
    calc _ ≤ ENNReal.ofReal K ^ (2 : ℝ) := by
          apply ENNReal.rpow_le_rpow _ (by norm_num)
          simpa using h
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg hK (by norm_num)]
          norm_num
  have h4 : variance f μ ≤ K ^ 2 := by
    rw [variance]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  calc Real.sqrt (variance f μ) ≤ Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt h4
    _ = K := Real.sqrt_sq hK

/-- The growth bound: `A(t), Â(t) ≤ C t^{3/5}` for `t ≥ 4`, and `Â*(N) ≤ C N^{3/5}`. -/
public theorem growth_bound (h4 : Deficit.Stmt) (h5 : RoughBounds.Stmt) (η : Mollifier) (Cw : ℝ)
    (hCw : 1 ≤ Cw) : ∃ CB : ℝ, 0 < CB ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
      (∀ t : ℝ, 2 ≤ t → 1 ≤ twoEndedGrowthSize η d v P ξ t) ∧
      (∀ t : ℝ, 4 ≤ t → hatGrowthSize η d v P ξ t ≤ CB * t ^ (3 / 5 : ℝ)) ∧
      (∀ t : ℝ, 4 ≤ t → twoEndedGrowthSize η d v P ξ t ≤ CB * t ^ (3 / 5 : ℝ)) ∧
      (∀ t : ℝ, 4 ≤ t → hatGrowthSizeMax η d v P ξ t ≤ CB * t ^ (3 / 5 : ℝ)) := by
  obtain ⟨CD, hCD, hD⟩ := h4 η Cw hCw
  obtain ⟨CR, Cp, hCR, hCp, hR⟩ := h5 η Cw hCw
  refine ⟨1 + max CD (Cp 2), by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw
  have hA1 : ∀ t : ℝ, 1 ≤ twoEndedGrowthSize η d v P ξ t := fun t => by
    unfold twoEndedGrowthSize
    linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 t 0 0) P)]
  have hAle : ∀ t : ℝ, 4 ≤ t →
      twoEndedGrowthSize η d v P ξ t ≤ (1 + max CD (Cp 2)) * t ^ (3 / 5 : ℝ) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have hsq : Real.sqrt (variance (twoEndedHeight η d v ξ 0 t 0 0) P) ≤ Cp 2 * Real.sqrt t := by
      refine sqrt_variance_le _ (by have := hCp 2; positivity) ?_
      have := (hR d v hw.toWindow ⊤ (by simp) le_top Ω P ξ hξ 0 t (by linarith) 0 0).2.2 2
        (by norm_num)
      simpa using this
    have h1 : t ^ (1 / 2 : ℝ) ≤ t ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have h0 : (1 : ℝ) ≤ t ^ (3 / 5 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have hsqrt : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
    have hmax := le_max_right CD (Cp 2)
    have hCp2 := hCp 2
    unfold twoEndedGrowthSize
    calc 1 + Real.sqrt (variance (twoEndedHeight η d v ξ 0 t 0 0) P)
        ≤ 1 * t ^ (3 / 5 : ℝ) + max CD (Cp 2) * t ^ (3 / 5 : ℝ) := by
          rw [hsqrt] at hsq
          have : Cp 2 * t ^ (1 / 2 : ℝ) ≤ max CD (Cp 2) * t ^ (3 / 5 : ℝ) :=
            mul_le_mul hmax h1 (by positivity) (by positivity)
          linarith
      _ = _ := by ring
  have hhat : ∀ t : ℝ, 4 ≤ t →
      hatGrowthSize η d v P ξ t ≤ (1 + max CD (Cp 2)) * t ^ (3 / 5 : ℝ) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have h0 : (1 : ℝ) ≤ t ^ (3 / 5 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have hmax := le_max_left CD (Cp 2)
    have hD' := (hD Ω P ξ hξ d v hw).2.2.2.2.1 t (by linarith)
    unfold hatGrowthSize
    refine max_le (hAle t ht) ?_
    have : CD * t ^ (3 / 5 : ℝ) ≤ max CD (Cp 2) * t ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right hmax (by positivity)
    nlinarith [hD'.2]
  refine ⟨fun t ht => hA1 t, hhat, hAle, ?_⟩
  intro t ht
  unfold hatGrowthSizeMax
  have hne : Nonempty (Finset.Icc 4 ⌊t⌋₊) := ⟨⟨4, by
    simp only [Finset.mem_Icc]
    exact ⟨le_rfl, Nat.le_floor (by exact_mod_cast ht)⟩⟩⟩
  refine ciSup_le fun j => ?_
  have hj := j.2
  rw [Finset.mem_Icc] at hj
  have hjt : ((j : ℕ) : ℝ) ≤ t := (Nat.le_floor_iff (by linarith)).1 hj.2 |> fun h => h
  have h4j : (4 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hj.1
  calc _ ≤ (1 + max CD (Cp 2)) * ((j : ℕ) : ℝ) ^ (3 / 5 : ℝ) := hhat _ h4j
    _ ≤ _ := by
      gcongr

end AttachGrowth

end KPZ
