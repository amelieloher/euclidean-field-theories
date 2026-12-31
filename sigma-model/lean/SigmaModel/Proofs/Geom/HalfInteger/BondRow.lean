module

public import SigmaModel.Statements.Geom.HalfInteger
public import SigmaModel.Proofs.Geom.HalfInteger.Telescoping
public import Mathlib.Analysis.PSeries

/-! HalfIntegerBondRow, P2:L3964–3970. -/

public section

open Filter Topology

namespace SigmaModel

private theorem row_inv_summable (v : ℝ) (hv : 0 < v) :
    Summable (fun l : ℤ => (v + ((l : ℝ) + 1 / 2) ^ 2)⁻¹) := by
  have hs := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)
  refine hs.of_nonneg_of_le (fun l => by positivity) fun l => ?_
  have h : (l : ℝ) + 1 / 2 ≠ 0 := by
    intro he
    have he' : (2 * l + 1 : ℤ) = 0 := by
      exact_mod_cast (show (2 : ℝ) * l + 1 = 0 by linarith)
    omega
  rw [Real.rpow_two, sq_abs]
  simpa only [one_div] using inv_anti₀ (sq_pos_of_ne_zero h) (le_add_of_nonneg_left hv.le)

private theorem row_primitive_bound (v : ℝ) (hv : 0 < v) (x : ℝ) :
    ‖x / (v + x ^ 2)‖ ≤ Real.sqrt ((v + x ^ 2)⁻¹) := by
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, div_pow]
  apply Real.sqrt_le_sqrt
  have ha : 0 < v + x ^ 2 := by positivity
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (v + x ^ 2) ^ 2) ha).2
  nlinarith [mul_pos hv ha]

private theorem row_primitive_limit (v : ℝ) (hv : 0 < v) (i : ℕ → ℤ)
    (hi : Function.Injective i) :
    Tendsto (fun n => ((i n : ℝ) + 1 / 2) /
      (v + ((i n : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) := by
  have hs := (row_inv_summable v hv).comp_injective hi
  have ht := hs.tendsto_atTop_zero
  apply squeeze_zero_norm (fun n => row_primitive_bound v hv ((i n : ℝ) + 1 / 2))
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp ht)

theorem HalfIntegerBondRow.proof : HalfIntegerBondRow.Stmt := by
  intro v hv
  dsimp only
  let A (l : ℤ) := v + ((l : ℝ) + 1 / 2) ^ 2
  let g (l : ℤ) := ((l : ℝ) + 1 / 2) / A l
  let b (l : ℤ) := (A l * A (l + 1))⁻¹
  have hA (l : ℤ) : 0 < A l := by dsimp [A]; positivity
  have hs : Summable (fun l => (A l)⁻¹) := row_inv_summable v hv
  have hb : Summable b := by
    refine (hs.mul_left v⁻¹).of_nonneg_of_le (fun l => by dsimp [b]; positivity) ?_
    intro l
    dsimp [b]
    rw [mul_inv]
    calc
      (A l)⁻¹ * (A (l + 1))⁻¹ ≤ (A l)⁻¹ * v⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact inv_anti₀ hv (le_add_of_nonneg_right (sq_nonneg _))
      _ = _ := mul_comm ..
  have hf (l : ℤ) :
      (1 + 4 * v) * b l = (A l)⁻¹ + (A (l + 1))⁻¹ - 2 * (g l - g (l + 1)) := by
    dsimp [b, g, A]
    push_cast
    field_simp
    ring
  let he := Equiv.addRight (1 : ℤ)
  have hs' : Summable (fun l => (A (l + 1))⁻¹) := hs.comp_injective he.injective
  have hd : Summable (fun l => g l - g (l + 1)) := by
    have h := ((hs.add hs').sub (hb.mul_left (1 + 4 * v))).mul_left (1 / 2)
    refine h.congr fun l => ?_
    rw [hf]
    ring
  have hzero := HalfInteger.tsum_sub_succ_eq_zero g hd
    (row_primitive_limit v hv (fun n => n) Nat.cast_injective)
    (row_primitive_limit v hv (fun n => -(n : ℤ)) (neg_injective.comp Nat.cast_injective))
  refine ⟨hb, hs, ?_⟩
  have htotal : (1 + 4 * v) * (∑' l, b l) = 2 * ∑' l, (A l)⁻¹ := by
    rw [← hb.tsum_mul_left]
    simp_rw [hf]
    rw [(hs.add hs').tsum_sub (hd.mul_left 2), hs.tsum_add hs', hd.tsum_mul_left, hzero]
    have hshift := he.tsum_eq (fun l => (A l)⁻¹)
    change (∑' l, (A (l + 1))⁻¹) = ∑' l, (A l)⁻¹ at hshift
    rw [hshift]
    ring
  have hden : 0 < 1 + 4 * v := by positivity
  calc
    (∑' l, b l) = (2 * ∑' l, (A l)⁻¹) / (1 + 4 * v) := by
      apply (eq_div_iff hden.ne').2
      linarith
    _ = _ := by ring

end SigmaModel

