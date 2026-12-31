module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Averaging the three loss terms from Step 3 of the proof of Lemma 9.22. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.IntervalLocal

public theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) hx]
  linarith only [Real.add_one_le_exp x]

public theorem displacement_factor_le {M : ℝ} (hM : 0 < M) :
    (1 + M ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 / M := by
  have hp : 0 < 1 + M ^ 2 := by positivity
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, one_div,
    inv_le_inv₀ (Real.sqrt_pos.2 hp) hM]
  calc
    M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM.le).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (by norm_num))

public theorem average_loss {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (n : ℕ) {A M C c C₁ : ℝ} (hA : 1 ≤ A)
    (hM : 0 < M) (hC : 0 ≤ C) (hc : 0 < c)
    {w : ℕ → ℝ} (hw : ∀ j ∈ Finset.range n, 0 ≤ w j)
    (hwSum : ∑ j ∈ Finset.range n, w j ≤ n * (C₁ * A))
    {E : ℕ → Set Ω} {H D : ℕ → ℝ≥0∞}
    (hH : ∑ j ∈ Finset.range n, H j ≤ ENNReal.ofReal (n * (C * Real.exp (-(c * (M / 3))))))
    (hD : ∑ j ∈ Finset.range n, D j ≤ ENNReal.ofReal (n * (C * (1 + M ^ 2) ^ (-(1 / 2 : ℝ)))))
    (hE : ∀ j ∈ Finset.range n, P (E j) ≤ 2 *
      (ENNReal.ofReal (5 * w j / (M * A) + Real.exp (-(M * A) / 3)) + H j + D j)) :
    ∑ j ∈ Finset.range n, P.real (E j) ≤ n * (2 * (5 * C₁ + 3 + 3 * C / c + C) / M) := by
  let S := Finset.range n
  let f j := 5 * w j / (M * A) + Real.exp (-(M * A) / 3)
  have hAp : 0 < A := by linarith
  have hf j hj : 0 ≤ f j := add_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (hw j hj)) (by positivity)) (Real.exp_pos _).le
  have hHf : (∑ j ∈ S, H j) ≠ ⊤ := ne_of_lt (hH.trans_lt ENNReal.ofReal_lt_top)
  have hDf : (∑ j ∈ S, D j) ≠ ⊤ := ne_of_lt (hD.trans_lt ENNReal.ofReal_lt_top)
  have hHreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
  have hDreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rw [ENNReal.toReal_ofReal (by positivity)] at hHreal hDreal
  have hbound0 : ∑ j ∈ S, P (E j) ≤
      2 * (ENNReal.ofReal (∑ j ∈ S, f j) + (∑ j ∈ S, H j) + (∑ j ∈ S, D j)) := by
    have hh := Finset.sum_le_sum hE
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← ENNReal.ofReal_sum_of_nonneg hf] at hh
    exact hh
  have htop : 2 * (ENNReal.ofReal (∑ j ∈ S, f j) +
      (∑ j ∈ S, H j) + (∑ j ∈ S, D j)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hHf⟩, hDf⟩)
  have hh := ENNReal.toReal_mono htop hbound0
  rw [ENNReal.toReal_sum (fun j _ => measure_ne_top P (E j)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hHf⟩) hDf,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hHf,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hf)] at hh
  have hExp : Real.exp (-(M * A) / 3) ≤ 3 / M := by
    have he := exp_neg_le_inv (show 0 < M * A / 3 by positivity)
    rw [← neg_div] at he
    refine he.trans ?_
    have hMA : M ≤ M * A := le_mul_of_one_le_right hM.le hA
    rw [one_div_div]
    exact div_le_div_of_nonneg_left (by norm_num) hM hMA
  have hSumf : ∑ j ∈ S, f j ≤ n * ((5 * C₁ + 3) / M) := by
    dsimp only [f]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    have he : ∑ j ∈ S, 5 * w j / (M * A) = 5 * (∑ j ∈ S, w j) / (M * A) := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [he]
    calc
      _ ≤ 5 * (n * (C₁ * A)) / (M * A) + n * (3 / M) :=
        add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwSum (by norm_num)) (by positivity))
          (mul_le_mul_of_nonneg_left hExp (by positivity))
      _ = _ := by field_simp
  have hHi : (∑ j ∈ S, H j).toReal ≤ n * ((3 * C / c) / M) := by
    refine hHreal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hh := exp_neg_le_inv (show 0 < c * (M / 3) by positivity)
    calc
      _ ≤ C * (1 / (c * (M / 3))) := mul_le_mul_of_nonneg_left hh hC
      _ = _ := by ring
  have hDi : (∑ j ∈ S, D j).toReal ≤ n * (C / M) := by
    refine hDreal.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (displacement_factor_le hM) hC).trans_eq (by ring)) (by positivity))
  change (∑ j ∈ S, P.real (E j)) ≤ _
  refine hh.trans ?_
  calc
    _ ≤ 2 * (n * ((5 * C₁ + 3) / M) + n * ((3 * C / c) / M) + n * (C / M)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hSumf hHi) hDi) (by norm_num)
    _ = _ := by ring

end KPZ.IntervalLocal
