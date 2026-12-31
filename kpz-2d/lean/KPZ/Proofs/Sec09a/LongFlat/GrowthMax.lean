module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Proofs.Sec09a.LongFlat.UniformGrowth
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Integer maxima and real observation times

The uniform divergence of `Â*(t)` in Step 1 and the integer maximizers used in
Steps 2 and 3 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem le_hatGrowthSizeMax {j : ℕ} {t : ℝ} (hj : 4 ≤ j) (hjt : (j : ℝ) ≤ t) :
    hatGrowthSize η d v P ξ j ≤ hatGrowthSizeMax η d v P ξ t := by
  let J := Finset.Icc 4 ⌊t⌋₊
  let j' : J := ⟨j, Finset.mem_Icc.2 ⟨hj, Nat.le_floor hjt⟩⟩
  exact le_ciSup (f := fun i : J => hatGrowthSize η d v P ξ (i : ℕ))
    (Set.finite_range _).bddAbove j'

theorem exists_hatGrowthSizeMax {t : ℝ} (ht : 4 ≤ t) :
    ∃ j : ℕ, 4 ≤ j ∧ (j : ℝ) ≤ t ∧ hatGrowthSize η d v P ξ j = hatGrowthSizeMax η d v P ξ t := by
  let J := Finset.Icc 4 ⌊t⌋₊
  have : Nonempty J := ⟨⟨4, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_floor (by exact_mod_cast ht)⟩⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite
    (f := fun i : J => hatGrowthSize η d v P ξ (i : ℕ))
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.1 j.property
  exact ⟨j, hj₁, (Nat.cast_le.2 hj₂).trans (Nat.floor_le (by linarith)), hj⟩

theorem exists_ratioMax {t : ℝ} (ht : 4 ≤ t) (δ : ℝ) :
    ∃ j : ℕ, IsRatioMax η d v P ξ δ j t := by
  let J := Finset.Icc 4 ⌊t⌋₊
  let f (i : J) := hatGrowthSize η d v P ξ (i : ℕ) / ((i : ℕ) : ℝ) ^ δ
  have : Nonempty J := ⟨⟨4, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_floor (by exact_mod_cast ht)⟩⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.1 j.property
  refine ⟨j, hj₁, (Nat.cast_le.2 hj₂).trans (Nat.floor_le (by linarith)), ?_⟩
  intro i hi hit
  rw [show hatGrowthSize η d v P ξ (j : ℕ) / ((j : ℕ) : ℝ) ^ δ = f j from rfl, hj]
  let i' : J := ⟨i, Finset.mem_Icc.2 ⟨hi, Nat.le_floor hit⟩⟩
  exact le_ciSup (Set.finite_range f).bddAbove i'

/-- The uniform divergence in Step 1, for the real observation time used in Step 2. -/
theorem uniformHatGrowthSizeMax (htest : LocalTest.Stmt) (htails : SampledPathTails.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) (b : ℝ) :
    ∃ t₀ : ℝ, 4 ≤ t₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ t : ℝ, t₀ ≤ t → b < hatGrowthSizeMax η d v P ξ t := by
  obtain ⟨K, hK, h⟩ := logarithmBoundOfLocalTests htest htails η Cw hCw
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (2 * Real.exp (K * max 1 b ^ 5)))
  have hN₄ : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN.le
  have hlog : K * max 1 b ^ 5 < Real.log ((N : ℝ) / 2) := by
    rw [← Real.log_exp (K * max 1 b ^ 5)]
    apply Real.log_lt_log (Real.exp_pos _)
    linarith only [(le_max_right 4 (2 * Real.exp (K * max 1 b ^ 5))).trans_lt hN]
  refine ⟨N, hN₄, ?_⟩
  intro Ω _ P _ ξ hξ d v hw t ht
  have hA := h Ω P ξ hξ d v hw N (by exact_mod_cast hN₄)
  have hA0 : 0 ≤ twoEndedGrowthSize η d v P ξ N := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hlt : max 1 b < twoEndedGrowthSize η d v P ξ N := by
    by_contra! hle
    exact (hlog.trans_le hA).not_ge (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hA0 hle 5) hK.le)
  exact ((le_max_right 1 b).trans_lt hlt).trans_le
    ((le_max_left _ _).trans (le_hatGrowthSizeMax (η := η) (P := P) (ξ := ξ)
      (by exact_mod_cast hN₄) ht))

end KPZ.LongFlat
