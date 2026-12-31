module

public import SigmaModel.Statements.Grad.Product
public import SigmaModel.Proofs.Grad.MultiplierProduct.PowerSum
public import SigmaModel.Proofs.Grad.MultiplierProduct.LogTaylor

/-!
# p.grad.product/product (`GradMultiplierProduct`, P2:L3472–3474, L3491)
Expanding `log (A_j / L²)` costs a multiple of `∑_{j<i} b_j^(-5/4)`, which is
`O(b_i^(-1/4))`. The trace prefix bound is the hypothesis of the statement.
-/

public section

open SigmaModel.Grad
open scoped BigOperators

namespace SigmaModel

namespace GradMultiplierProduct

/-- The sum of `b_j^(-5/4)` below `i`, from the comparison with `H + J - j`. -/
private theorem sum_rpow_le {J i : ℕ} {H B : ℝ} {b : ℕ → ℝ} (hH : 1 ≤ H) (hB : 1 ≤ B)
    (hb : ∀ j ≤ J, (H + (J - j : ℕ)) / B ≤ b j ∧ b j ≤ B * (H + (J - j : ℕ)))
    (hi : i ≤ J) (hbi : 0 < b i) :
    ∑ j ∈ Finset.range i, b j ^ (-(5 / 4 : ℝ)) ≤
      4 * B ^ (5 / 4 : ℝ) * B ^ (1 / 4 : ℝ) * b i ^ (-(1 / 4 : ℝ)) := by
  have hB0 : 0 < B := by linarith
  set m : ℝ := H + (J - i : ℕ) with hm
  have hm0 : 0 < m := by
    have : (0 : ℝ) ≤ (J - i : ℕ) := Nat.cast_nonneg _
    linarith
  have hterm : ∀ j ∈ Finset.range i, b j ^ (-(5 / 4 : ℝ)) ≤
      B ^ (5 / 4 : ℝ) * (m + (i - j : ℕ)) ^ (-(1 + 1 / 4 : ℝ)) := by
    intro j hj
    have hji : j < i := Finset.mem_range.1 hj
    have he : H + ((J - j : ℕ) : ℝ) = m + (i - j : ℕ) := by
      rw [hm, show J - j = (J - i) + (i - j) by omega, Nat.cast_add, add_assoc]
    have hpos : 0 < m + (i - j : ℕ) := by positivity
    have h := Real.rpow_le_rpow_of_nonpos (div_pos hpos hB0)
      (he ▸ (hb j (hji.le.trans hi)).1) (show -(5 / 4 : ℝ) ≤ 0 by norm_num)
    refine h.trans (le_of_eq ?_)
    rw [Real.div_rpow hpos.le hB0.le, Real.rpow_neg hB0.le, div_inv_eq_mul, mul_comm]
    norm_num
  have hreflect : ∑ j ∈ Finset.range i, (m + (i - j : ℕ)) ^ (-(1 + 1 / 4 : ℝ)) =
      ∑ k ∈ Finset.range i, (m + (k + 1 : ℕ)) ^ (-(1 + 1 / 4 : ℝ)) := by
    rw [← Finset.sum_range_reflect (fun k => (m + (k + 1 : ℕ)) ^ (-(1 + 1 / 4 : ℝ))) i]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j < i := Finset.mem_range.1 hj
    rw [show i - 1 - j + 1 = i - j by omega]
  have htail := sum_range_add_rpow_neg_le (p := 1 / 4) (by norm_num) hm0 i
  have hbm : m ^ (-(1 / 4 : ℝ)) ≤ B ^ (1 / 4 : ℝ) * b i ^ (-(1 / 4 : ℝ)) := by
    have hle : b i / B ≤ m := by
      rw [div_le_iff₀ hB0, mul_comm]
      exact (hb i hi).2
    have h := Real.rpow_le_rpow_of_nonpos (div_pos hbi hB0) hle
      (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
    refine h.trans (le_of_eq ?_)
    rw [Real.div_rpow hbi.le hB0.le, Real.rpow_neg hB0.le, div_inv_eq_mul, mul_comm]
  calc ∑ j ∈ Finset.range i, b j ^ (-(5 / 4 : ℝ))
      ≤ ∑ j ∈ Finset.range i, B ^ (5 / 4 : ℝ) * (m + (i - j : ℕ)) ^ (-(1 + 1 / 4 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = B ^ (5 / 4 : ℝ) * ∑ k ∈ Finset.range i, (m + (k + 1 : ℕ)) ^ (-(1 + 1 / 4 : ℝ)) := by
        rw [← Finset.mul_sum, hreflect]
    _ ≤ B ^ (5 / 4 : ℝ) * (m ^ (-(1 / 4 : ℝ)) / (1 / 4)) :=
        mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hB0.le _)
    _ = 4 * B ^ (5 / 4 : ℝ) * m ^ (-(1 / 4 : ℝ)) := by ring
    _ ≤ 4 * B ^ (5 / 4 : ℝ) * (B ^ (1 / 4 : ℝ) * b i ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hbm
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hB0.le _))
    _ = _ := by ring

/-- The relative correction of one multiplier: it is small, and its logarithm
differs from `-ν c / b` by a term of size `b^(-5/4)`. -/
private theorem step_bound {ν B E b c : ℝ} (hν : 0 ≤ ν) (hE : 0 ≤ E)
    (hb : 1 ≤ b) (hsmall : 2 * (ν * B + E) ≤ b) (hc0 : 0 ≤ c) (hcB : c ≤ B) :
    0 < 1 - ν * c / b + E * b ^ (-(5 / 4 : ℝ)) ∧
      |Real.log (1 - ν * c / b + E * b ^ (-(5 / 4 : ℝ))) + ν * (c / b)| ≤
        (2 * (ν * B + E) ^ 2 + E) * b ^ (-(5 / 4 : ℝ)) := by
  have hb0 : 0 < b := by linarith
  set w : ℝ := b ^ (-(5 / 4 : ℝ)) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hb0.le _
  have hw1 : w ≤ b⁻¹ := by
    rw [hw, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have hw2 : b⁻¹ ^ 2 ≤ w := by
    have he : b⁻¹ ^ 2 = b ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hb0.le, Real.rpow_two, inv_pow]
    rw [he, hw]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  set x : ℝ := -(ν * (c / b)) + E * w with hx
  have hν1 : ν * (c / b) ≤ ν * B * b⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcB hν)
      (inv_nonneg.2 hb0.le)
  have hν0 : 0 ≤ ν * (c / b) := mul_nonneg hν (div_nonneg hc0 hb0.le)
  have hEw : E * w ≤ E * b⁻¹ := mul_le_mul_of_nonneg_left hw1 hE
  have hEw0 : 0 ≤ E * w := mul_nonneg hE hw0
  have habs : |x| ≤ (ν * B + E) * b⁻¹ := by
    rw [abs_le]
    constructor <;> linarith
  have hhalf : |x| ≤ 1 / 2 := by
    refine habs.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hb0]
    linarith
  have he : 1 - ν * c / b + E * w = 1 + x := by rw [hx]; ring
  rw [he]
  refine ⟨by linarith [(abs_le.1 hhalf).1], ?_⟩
  have hsq : x ^ 2 ≤ (ν * B + E) ^ 2 * w := by
    have h := pow_le_pow_left₀ (abs_nonneg x) habs 2
    rw [sq_abs, mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw2 (sq_nonneg _))
  have hlog := abs_log_one_add_sub_self_le hhalf
  have hsum : Real.log (1 + x) + ν * (c / b) = (Real.log (1 + x) - x) + E * w := by
    rw [hx]; ring
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hEw0]
  linarith

end GradMultiplierProduct

/-- p.grad.product/product, P2:L3472–3474. -/
theorem GradMultiplierProduct.proof : GradMultiplierProduct.Stmt := by
  intro n L hn hL B E hB hE
  have hν : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hB0 : 0 < B := by linarith
  set ν : ℝ := (n : ℝ) - 2 with hνdef
  set K : ℝ := 2 * (ν * B + E) ^ 2 + E with hK
  have hK0 : 0 ≤ K := by positivity
  set S : ℝ := 4 * B ^ (5 / 4 : ℝ) * B ^ (1 / 4 : ℝ) with hS
  have hS0 : 0 ≤ S := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hB0.le _))
    (Real.rpow_nonneg hB0.le _)
  refine ⟨K * S + B, max 1 (2 * (ν * B + E)), add_pos_of_nonneg_of_pos (mul_nonneg hK0 hS0) hB0,
    le_max_left _ _, ?_⟩
  intro J H b c hH hb hc htr A G
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hb1 : ∀ j ≤ J, 1 ≤ b j := fun j hj => hH1.trans (hb j hj).1
  have hstep : ∀ j < J, 0 < 1 - ν * c j / b j + E * b j ^ (-(5 / 4 : ℝ)) ∧
      |Real.log (1 - ν * c j / b j + E * b j ^ (-(5 / 4 : ℝ))) + ν * (c j / b j)| ≤
        K * b j ^ (-(5 / 4 : ℝ)) := fun j hj =>
    GradMultiplierProduct.step_bound hν hE (hb1 j hj.le)
      ((le_max_right _ _).trans (hH.trans (hb j hj.le).1)) (hc j hj).1 (hc j hj).2
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hA : ∀ j, A j = (L : ℝ) ^ 2 * (1 - ν * c j / b j + E * b j ^ (-(5 / 4 : ℝ))) :=
    fun j => rfl
  have hApos : ∀ j < J, 0 < A j := fun j hj => by
    rw [hA]
    exact mul_pos (pow_pos hL0 2) (hstep j hj).1
  refine ⟨hApos, fun l i hli hi => ?_⟩
  have hGpos : ∀ k ≤ J, 0 < G k := fun k hk =>
    Finset.prod_pos fun j hj => hApos j ((Finset.mem_range.1 hj).trans_le hk)
  have hl : l ≤ J := hli.trans hi
  refine ⟨hGpos l hl, hGpos i hi, ?_⟩
  have hbl : 0 < b l := by linarith [hb1 l hl]
  have hbi : 0 < b i := by linarith [hb1 i hi]
  have hmem : ∀ j ∈ Finset.Ico l i, j < J := fun j hj => (Finset.mem_Ico.1 hj).2.trans_le hi
  have hratio : G i / G l = ∏ j ∈ Finset.Ico l i, A j := by
    rw [div_eq_iff (hGpos l hl).ne', mul_comm]
    exact (Finset.prod_range_mul_prod_Ico A hli).symm
  have hlogA : Real.log (∏ j ∈ Finset.Ico l i, A j) =
      ((2 * (i - l) : ℕ) : ℝ) * Real.log L +
        ∑ j ∈ Finset.Ico l i, Real.log (1 - ν * c j / b j + E * b j ^ (-(5 / 4 : ℝ))) := by
    rw [Real.log_prod fun j hj => (hApos j (hmem j hj)).ne']
    have h : ∀ j ∈ Finset.Ico l i, Real.log (A j) =
        2 * Real.log L + Real.log (1 - ν * c j / b j + E * b j ^ (-(5 / 4 : ℝ))) := by
      intro j hj
      rw [hA, Real.log_mul (pow_ne_zero 2 hL0.ne') (hstep j (hmem j hj)).1.ne', Real.log_pow]
      norm_num
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
    ring
  have hlog : Real.log (G i / G l / ((L : ℝ) ^ (2 * (i - l)) * (b i / b l))) =
      (∑ j ∈ Finset.Ico l i,
        (Real.log (1 - ν * c j / b j + E * b j ^ (-(5 / 4 : ℝ))) + ν * (c j / b j))) -
      (ν * (∑ j ∈ Finset.Ico l i, c j / b j) - Real.log (b l / b i)) := by
    have hP : (∏ j ∈ Finset.Ico l i, A j) ≠ 0 :=
      (Finset.prod_pos fun j hj => hApos j (hmem j hj)).ne'
    rw [hratio, Real.log_div hP (mul_ne_zero (pow_ne_zero _ hL0.ne')
        (div_ne_zero hbi.ne' hbl.ne')),
      Real.log_mul (pow_ne_zero _ hL0.ne') (div_ne_zero hbi.ne' hbl.ne'), Real.log_pow,
      Real.log_div hbi.ne' hbl.ne', Real.log_div hbl.ne' hbi.ne', hlogA,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hsum : |∑ j ∈ Finset.Ico l i,
        (Real.log (1 - ν * c j / b j + E * b j ^ (-(5 / 4 : ℝ))) + ν * (c j / b j))| ≤
      K * S * b i ^ (-(1 / 4 : ℝ)) := by
    have hsub : Finset.Ico l i ⊆ Finset.range i := fun j hj =>
      Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
    have hS' := GradMultiplierProduct.sum_rpow_le hH1 hB (fun j hj => (hb j hj).2) hi hbi
    calc _ ≤ ∑ j ∈ Finset.Ico l i, K * b j ^ (-(5 / 4 : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j hj => (hstep j (hmem j hj)).2)
      _ ≤ ∑ j ∈ Finset.range i, K * b j ^ (-(5 / 4 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ =>
            mul_nonneg hK0 (Real.rpow_nonneg
              (by linarith [hb1 j ((Finset.mem_range.1 hj).le.trans hi)]) _)
      _ ≤ K * (S * b i ^ (-(1 / 4 : ℝ))) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hS' hK0
      _ = _ := by ring
  have hlast : B / b i ≤ B * b i ^ (-(1 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hb1 i hi) (by norm_num)) hB0.le
  rw [hlog, add_mul]
  refine (abs_sub _ _).trans (add_le_add hsum ?_)
  exact (htr l i hli hi).trans hlast

end SigmaModel
