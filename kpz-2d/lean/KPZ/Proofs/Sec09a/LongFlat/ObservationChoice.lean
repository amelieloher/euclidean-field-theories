module

public import KPZ.Proofs.Sec09a.LongFlat.Observation
public import KPZ.Proofs.Sec09a.LongFlat.LevelCandidates
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import KPZ.Proofs.Sec09a.LongFlat.NewMaxPassage
import KPZ.Proofs.Sec09a.LongFlat.Passages
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Choosing the observation time in the lower-power case

The use of the missing late maximum in Step 3 of the proof of Lemma 9.13, and the
initial first-passage bound in Step 5 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {d v : ℝ} {P : Measure Ω}
  {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The missing late maximum supplies a ratio maximum on the required shorter interval. -/
theorem observationRatioMax {K δ ζ t : ℝ} {T : ℕ} (hT : 4 ≤ T) (ht : 4 ≤ ⌊t⌋₊)
    (hδ : 0 < δ) (hK : 0 < K) (hlarge : K * (T : ℝ) ^ (3 / 5 : ℝ) < (⌊t⌋₊ : ℝ) ^ (ζ - δ))
    (hlower : (⌊t⌋₊ : ℝ) ^ ζ ≤ hatGrowthSizeMax η d v P ξ ⌊t⌋₊)
    (hupper : ∀ j : ℕ, 4 ≤ j → hatGrowthSize η d v P ξ j ≤ K * (j : ℝ) ^ (3 / 5 : ℝ))
    (hearly : ∀ j : ℕ, IsRatioMax η d v P ξ δ j t → (j : ℝ) < (1 / (T : ℝ)) * t) :
    ∃ r : ℕ, T ≤ r ∧ IsRatioMax η d v P ξ δ r (r * T : ℕ) := by
  let u := ⌊t⌋₊
  have htR : (4 : ℝ) ≤ u := by exact_mod_cast ht
  have ht₀ : 0 ≤ t := by
    by_contra! h
    simp [u, Nat.floor_of_nonpos h.le] at htR
    norm_num at htR
  have hu : (u : ℝ) ≤ t := Nat.floor_le ht₀
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hu₀ : (0 : ℝ) < u := by linarith
  obtain ⟨r, hr⟩ := exists_ratioMax (η := η) (P := P) (ξ := ξ) (d := d) (v := v) (htR.trans hu) δ
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by have := hr.1; omega)
  have hrT : (r * T : ℕ) ≤ u := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    have h := hearly r hr
    rw [one_div, inv_mul_eq_div] at h
    exact ((lt_div_iff₀ hT₀).1 h).le
  have hmax : IsRatioMax η d v P ξ δ r (r * T : ℕ) := by
    refine ⟨hr.1, Nat.cast_le.2 (by simpa only [mul_one] using Nat.mul_le_mul_left r (by omega : 1 ≤ T)), ?_⟩
    exact fun j hj hj' => hr.2.2 j hj (hj'.trans ((Nat.cast_le.2 hrT).trans hu))
  refine ⟨r, ?_, hmax⟩
  by_contra! hsmall
  obtain ⟨j, hj, hjU, hjmax⟩ := exists_hatGrowthSizeMax (P := P) (ξ := ξ) (η := η) (d := d) (v := v) htR
  have hratio := hatGrowthSize_le_at_ratioMax hr hj (hjU.trans hu)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by have := hr.1; omega)
  have hdiv : (j : ℝ) / r ≤ u :=
    (div_le_iff₀ hr₀).2 (hjU.trans (le_mul_of_one_le_right hu₀.le hr1))
  have hg := one_le_hatGrowthSize (η := η) (d := d) (v := v) (P := P) (ξ := ξ) (r : ℝ)
  rw [← hjmax] at hlower
  have hmain := hlower.trans (hratio.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdiv hδ.le) (by linarith)))
  have hmain' : (u : ℝ) ^ (ζ - δ) ≤ hatGrowthSize η d v P ξ r := by
    rw [Real.rpow_sub hu₀, div_le_iff₀ (Real.rpow_pos_of_pos hu₀ _)]
    exact hmain
  exact hlarge.not_ge (hmain'.trans ((hupper r hr.1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀.le (Nat.cast_le.2 hsmall.le) (by norm_num)) hK.le)))

/-- The uniform upper growth bound makes the first passage exceed the finite initial range. -/
theorem initialPassage_ge {K h : ℝ} {T r : ℕ} (hK : 0 < K) (hr : 1 ≤ r)
    (hT : (64 : ℝ) ≤ (T : ℝ) ^ (0.99 : ℝ)) (hh : K * 64 ^ (3 / 5 : ℝ) < h)
    (hupper : ∀ j : ℕ, 4 ≤ j → hatGrowthSize η d v P ξ j ≤ K * (j : ℝ) ^ (3 / 5 : ℝ)) :
    64 ≤ levelPassages η d v P ξ r T h 0 := by
  unfold levelPassages passageHeight
  simp only [pow_zero, one_mul]
  apply le_cappedPassage
  · apply Nat.le_floor
    exact hT.trans (le_mul_of_one_le_left (by positivity) (show (1 : ℝ) ≤ r by exact_mod_cast hr))
  · intro j hj hj64
    exact (hupper j hj).trans_lt ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hj64.le) (by norm_num)) hK.le).trans_lt hh)

end KPZ.LongFlat
