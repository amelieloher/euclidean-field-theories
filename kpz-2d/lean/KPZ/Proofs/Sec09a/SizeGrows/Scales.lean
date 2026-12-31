module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith

/-!
# Comparing earlier real times with a late integer maximum

The real-time part of Proposition 9.17 (Step 2 of its proof). At large
times the integer portion of the length is split into at most two admissible
summands, and the remaining length lies in `[2, 3)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SizeGrowsProof

theorem size_one_le (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    1 ≤ twoEndedGrowthSize η d v P ξ t := le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem hat_size_one_le (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    1 ≤ hatGrowthSize η d v P ξ t :=
  (size_one_le η d v P ξ t).trans (le_max_left _ _)

/-- The subadditivity of the enlarged size and its boundedness on bounded intervals. -/
theorem hat_size_bounds (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow Cw d v →
        (∀ t : ℝ, 2 ≤ t → hatGrowthSize η d v P ξ t ≤ K * t) ∧
        ∀ s t : ℝ, 2 ≤ s → 2 ≤ t →
          hatGrowthSize η d v P ξ (s + t) ≤
            D * (hatGrowthSize η d v P ξ s + hatGrowthSize η d v P ξ t) := by
  obtain ⟨D, hD, hdef⟩ := deficit_bounds η Cw hCw
  obtain ⟨_, Cp, _, hCp, hrough⟩ := roughBounds η Cw hCw
  have hCp₂ := hCp 2
  refine ⟨D, 1 + Cp 2 + D, hD, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw
  have hd := hdef Ω P ξ hξ d v hw
  refine ⟨?_, hd.2.2.2.2.2.2⟩
  intro t ht
  let Y := twoEndedHeight η d v ξ 0 t 0 0
  have hY := (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 t (by linarith)).2.1 0 0
  have hh := (hrough d v hw.toWindow ⊤ (by simp) le_top Ω P ξ hξ 0 t
    (by linarith) 0 0).2.2 2 (by norm_num)
  simp only [sub_zero] at hh
  have hnorm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (by positivity), toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofReal_ne_top
      (hY.sub_const _).aestronglyMeasurable] at hnorm
  simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
    Real.norm_eq_abs, sq_abs] at hnorm
  have hsqrt : Real.sqrt t ≤ t := by
    calc
      _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ht])
      _ = t := Real.sqrt_sq (by linarith only [ht])
  have hvar : Real.sqrt (variance Y P) ≤ Cp 2 * t := by
    rw [Real.sqrt_eq_rpow, variance_eq_integral hY.aemeasurable, one_div]
    exact hnorm.trans (mul_le_mul_of_nonneg_left hsqrt hCp₂.le)
  have hpow : t ^ (3 / 5 : ℝ) ≤ t := by
    calc
      _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [ht]) (by norm_num)
      _ = t := Real.rpow_one _
  have hDle := (hd.2.2.2.2.1 t ht).2.trans (mul_le_mul_of_nonneg_left hpow hD.le)
  unfold hatGrowthSize twoEndedGrowthSize
  change max (1 + Real.sqrt (variance Y P)) _ ≤ _
  exact max_le (by nlinarith only [hvar, ht, mul_nonneg hD.le (show 0 ≤ t by linarith)])
    (by nlinarith only [hDle, ht, mul_nonneg hCp₂.le (show 0 ≤ t by linarith)])

private theorem floor_partition {S T : ℝ} (hS : 6 ≤ S) (hST : S ≤ T) (hT : 16 ≤ T) :
    let j := ⌊S - 2⌋₊
    (j : ℝ) ≤ T / 2 ∨
      ∃ i k : ℕ, 4 ≤ i ∧ 4 ≤ k ∧ (i : ℝ) ≤ T / 2 ∧ (k : ℝ) ≤ T / 2 ∧ j = i + k := by
  intro j
  by_cases hj : (j : ℝ) ≤ T / 2
  · exact Or.inl hj
  right
  let q := ⌊T / 2⌋₊
  have hq : (q : ℝ) ≤ T / 2 := Nat.floor_le (by linarith)
  have hq8 : 8 ≤ q := Nat.le_floor (by linarith)
  have hjq : q < j := lt_of_not_ge fun h => hj ((Nat.cast_le.2 h).trans hq)
  have hj2q : j ≤ 2 * q := by
    have h₁ : (j : ℝ) ≤ S - 2 := Nat.floor_le (by linarith)
    have h₂ : T / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h₃ : (j : ℝ) ≤ 2 * (q : ℝ) := by linarith only [h₁, h₂, hST]
    exact_mod_cast h₃
  refine ⟨j / 2, j - j / 2, by omega, by omega, ?_, ?_, by omega⟩
  · exact (Nat.cast_le.2 (show j / 2 ≤ q by omega)).trans hq
  · exact (Nat.cast_le.2 (show j - j / 2 ≤ q by omega)).trans hq

/-- Extending the integer comparison to all real times at least two by
subadditivity and a remainder in `[2,3)`. -/
theorem size_at_earlier_time {F : ℝ → ℝ} {D K B S T : ℝ}
    (hD : 0 < D) (hK : 0 < K) (hB : 1 / 2 ≤ B) (hS : 2 ≤ S) (hST : S ≤ T) (hT : 16 ≤ T)
    (hlin : ∀ t, 2 ≤ t → F t ≤ K * t)
    (hadd : ∀ s t, 2 ≤ s → 2 ≤ t → F (s + t) ≤ D * (F s + F t))
    (hmax : ∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ T / 2 → (j : ℝ) ≤ S → F j ≤ B) :
    F S ≤ (12 * K + D * (1 + 2 * D + 6 * K)) * B := by
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hterm : 0 ≤ D * (1 + 2 * D + 6 * K) * B := by positivity
  by_cases hS6 : S < 6
  · have hs := (hlin S hS).trans (mul_le_mul_of_nonneg_left hS6.le hK.le)
    nlinarith only [hs, mul_le_mul_of_nonneg_left hB (show 0 ≤ 12 * K by positivity), hterm]
  have h6 := le_of_not_gt hS6
  let j := ⌊S - 2⌋₊
  have hj4 : 4 ≤ j := Nat.le_floor (show (4 : ℝ) ≤ S - 2 by linarith only [h6])
  have hjS : (j : ℝ) ≤ S - 2 := Nat.floor_le (by linarith only [h6])
  have hrem2 : 2 ≤ S - j := by linarith only [hjS]
  have hrem3 : S - j ≤ 3 := by
    have hh : S - 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hh]
  have hrem : F (S - j) ≤ 6 * K * B := by
    have h := (hlin (S - j) hrem2).trans (mul_le_mul_of_nonneg_left hrem3 hK.le)
    nlinarith only [h, mul_le_mul_of_nonneg_left hB (show 0 ≤ 6 * K by positivity)]
  have hjB : F j ≤ (1 + 2 * D) * B := by
    rcases floor_partition h6 hST hT with hj | ⟨i, k, hi, hk, hiT, hkT, hj⟩
    · exact (hmax j hj4 hj (by linarith only [hjS])).trans
        (le_mul_of_one_le_left hB0 (by linarith only [hD]))
    · have hji : j = i + k := hj
      have hji' : (j : ℝ) = (i : ℝ) + (k : ℝ) := by exact_mod_cast hji
      have hiS : (i : ℝ) ≤ S := by linarith only [hjS, hji', show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      have hkS : (k : ℝ) ≤ S := by linarith only [hjS, hji', show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
      have h := (hadd i k (by exact_mod_cast (show 2 ≤ i by omega))
        (by exact_mod_cast (show 2 ≤ k by omega))).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hmax i hi hiT hiS) (hmax k hk hkT hkS)) hD.le)
      rw [← hji'] at h
      nlinarith only [h, hB0]
  have hadd' := hadd j (S - j) (by exact_mod_cast (show 2 ≤ j by omega)) hrem2
  rw [add_sub_cancel] at hadd'
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hjB hrem) hD.le
  nlinarith only [hadd', hsum, mul_nonneg hK.le hB0]

end KPZ.SizeGrowsProof
