module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06

/-!
# l.smoothing: the free links of `Y_m(e)` and their number (10:120)

`Y_f`, the links of `Y_m(e)` off the tree, is a finite set with `|Y_f| ≤ 4(1 + 2(log β)^4)^4`, so
`(|Y_f|/c)^{1/2} ≤ 18 c^{-1/2} (1 + log β)^8`. The box and `pdist_le_iff` are copied from
M2 `Proofs/Localisation/Gauss.lean` and `Sums.lean` (not imported).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Smoothing

open YMFlow YMFlow.M2

theorem card_box (e : Link ℤ) (d : ℕ) : ((Lib.Gaussian.box e d).card : ℝ) = 4 * (1 + 2 * (d : ℝ)) ^ 4 := by
  have h : ∀ k : Dir, (Finset.Icc (e.1 k - d) (e.1 k + d)).card = 2 * d + 1 := by
    intro k
    rw [Int.card_Icc]
    omega
  simp only [Lib.Gaussian.box, Finset.card_product, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  ring

/-- `1 + 2x^4 ≤ 3(1 + x)^4` for `x ≥ 0`. -/
theorem one_add_two_pow_le {x : ℝ} (hx : 0 ≤ x) : 1 + 2 * x ^ 4 ≤ 3 * (1 + x) ^ 4 := by
  nlinarith [pow_le_pow_left₀ hx (le_add_of_nonneg_left zero_le_one : x ≤ 1 + x) 4,
    one_le_pow₀ (le_add_of_nonneg_right hx : (1 : ℝ) ≤ 1 + x) (n := 4)]

/-- The free links of `Y_m(e)` form a finite set, with `(|Y_f|/c)^{1/2} ≤ 18 c^{-1/2} (1 + log β)^8`. -/
theorem exists_Yf {β : ℝ} (hβ : 1 ≤ β) (e : Link ℤ) (b : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ Yf : Finset (Link ℤ), (∀ f, f ∈ Yf ↔ f ∈ nearLinks β e ∧ ¬ inTree b f) ∧
      Real.sqrt (Yf.card / c) ≤ 18 / Real.sqrt c * (1 + Real.log β) ^ 8 := by
  classical
  set L := Real.log β
  have hL : 0 ≤ L := Real.log_nonneg hβ
  set d := ⌊L ^ 4⌋₊
  refine ⟨(Lib.Gaussian.box e d).filter (fun f => f ∈ nearLinks β e ∧ ¬ inTree b f), fun f => ?_, ?_⟩
  · simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    exact Lib.Gaussian.mem_box (Nat.le_floor h.1)
  · have hd : (d : ℝ) ≤ L ^ 4 := Nat.floor_le (by positivity)
    have hcard : ((Lib.Gaussian.box e d).filter (fun f => f ∈ nearLinks β e ∧ ¬ inTree b f)).card ≤ (Lib.Gaussian.box e d).card :=
      Finset.card_filter_le _ _
    have h1 : (((Lib.Gaussian.box e d).filter (fun f => f ∈ nearLinks β e ∧ ¬ inTree b f)).card : ℝ) ≤
        (18 * (1 + L) ^ 8) ^ 2 := by
      refine (Nat.cast_le.2 hcard).trans ?_
      rw [card_box]
      have h3 : 1 + 2 * (d : ℝ) ≤ 3 * (1 + L) ^ 4 := by
        linarith [one_add_two_pow_le hL]
      have h4 := pow_le_pow_left₀ (by positivity) h3 4
      nlinarith [h4]
    rw [Real.sqrt_div' _ hc.le, div_eq_mul_inv, div_eq_mul_inv, mul_comm (18 : ℝ), mul_assoc,
      mul_comm _ (Real.sqrt c)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc Real.sqrt _ ≤ Real.sqrt ((18 * (1 + L) ^ 8) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 18 * (1 + L) ^ 8 := Real.sqrt_sq (by positivity)

/-- `1 + log β ≤ β` for `β > 0`. -/
theorem one_add_log_le {β : ℝ} (hβ : 0 < β) : 1 + Real.log β ≤ β := by
  linarith [Real.log_le_sub_one_of_pos hβ]

/-- `1 + log β ≤ (1 + 1/δ) β^δ` for `β ≥ 1`, `δ > 0`. -/
theorem one_add_log_le_rpow {β δ : ℝ} (hβ : 1 ≤ β) (hδ : 0 < δ) :
    1 + Real.log β ≤ (1 + 1 / δ) * β ^ δ := by
  have h1 : Real.log β ≤ β ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
  have h2 : 1 ≤ β ^ δ := Real.one_le_rpow hβ hδ.le
  rw [add_mul, one_mul, one_div_mul_eq_div]
  linarith

end YMFlow.M2.Proofs.Smoothing
