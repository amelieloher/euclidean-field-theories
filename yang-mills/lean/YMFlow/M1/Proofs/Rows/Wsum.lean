module

public import YMFlow.M1.Proofs.Rows.Count
import YMFlow.Lib.Graphs.Graphs01

/-!
# The rows of `W` (Statement 5.6)

For a link `e` of the torus: the sum over the terms `(x, Y)` with `e ∈ torusImage x Y` is at most the sum
over `Y` of `|Y|` times the bound of one term, and `|Y| (1 + d(Y))⁹ ≤ P exp(c d(Y))`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Rows

theorem card_term {n : ℕ} {r1 r2 : ℝ} (h1 : 0 ≤ r1) (x : ℝ≥0∞) :
    (n : ℝ≥0∞) * (ENNReal.ofReal r1 * (2 * (ENNReal.ofReal r2 * x))) =
      ENNReal.ofReal (n * r1 * (2 * r2)) * x := by
  rw [ENNReal.ofReal_mul (p := (n : ℝ) * r1) (by positivity),
    ENNReal.ofReal_mul (p := (n : ℝ)) (by positivity),
    ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]
  ring

theorem card_term2 {n : ℕ} {r : ℝ} (x : ℝ≥0∞) :
    (n : ℝ≥0∞) * (ENNReal.ofReal r * x) = ENNReal.ofReal (n * r) * x := by
  rw [ENNReal.ofReal_mul (p := (n : ℝ)) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ring

theorem tsum_translates_le {L : ℕ+} (e : Link (Torus L)) (b : Finset (Link ℤ) → ℝ≥0∞)
    (G : Pt (Torus L) × Finset (Link ℤ) → ℝ≥0∞)
    (hG : ∀ p, G p ≤ if e ∈ torusImage p.1 p.2 then b p.2 else 0) :
    ∑' p, G p ≤ ∑' Y, (Y.card : ℝ≥0∞) * b Y := by
  calc ∑' p, G p ≤ ∑' p : Pt (Torus L) × Finset (Link ℤ),
        (if e ∈ torusImage p.1 p.2 then b p.2 else 0) := ENNReal.tsum_le_tsum hG
    _ = ∑' Y, ∑' x : Pt (Torus L), (if e ∈ torusImage x Y then b Y else 0) := by
        refine (ENNReal.tsum_prod (f := fun (x : Pt (Torus L)) (Y : Finset (Link ℤ)) =>
          if e ∈ torusImage x Y then b Y else 0)).trans ?_
        exact ENNReal.tsum_comm
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun Y => ?_
        rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast card_translates_le e Y) _

theorem W_rows {L : ℕ+} (e : Link (Torus L)) {c β Cw : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (cn : Finset (Link ℤ) → ℝ≥0∞) (sD : Pt (Torus L) × Finset (Link ℤ) → ℕ → ℝ≥0∞)
    (hsD : ∀ p j, j ≤ 6 → sD p j ≤ ENNReal.ofReal (2 * β) * cn p.2)
    (hsum : ∑' Y, ENNReal.ofReal (Real.exp (c * (dOrigin Y : ℝ))) * cn Y ≤ ENNReal.ofReal Cw) :
    (∑' p, if e ∈ torusImage p.1 p.2 then
        ENNReal.ofReal ((1 + (sdiam (torusImage p.1 p.2) : ℝ)) ^ 9) * (sD p 1 + sD p 2)
      else 0) ≤ ENNReal.ofReal (4 * β * (4 * 2 ^ 4 * (13).factorial * Real.exp c / c ^ 13) * Cw) ∧
    ∀ j : ℕ, j ≤ 6 → (∑' p, if e ∈ torusImage p.1 p.2 then sD p j else 0) ≤
      ENNReal.ofReal (2 * β * (4 * 2 ^ 4 * (13).factorial * Real.exp c / c ^ 13) * Cw) := by
  set P : ℝ := 4 * 2 ^ 4 * (13).factorial * Real.exp c / c ^ 13 with hP
  have hP0 : 0 ≤ P := by positivity
  -- the pointwise bounds
  have hcard : ∀ Y : Finset (Link ℤ), (Y.card : ℝ) * (1 + (dOrigin Y : ℝ)) ^ 9 ≤
      P * Real.exp (c * (dOrigin Y : ℝ)) := fun Y =>
    ((mul_le_mul_of_nonneg_right (Lib.Graphs.card_le_ball Y) (by positivity)).trans
      (by rw [mul_comm]; exact poly_le_exp hc _ (Nat.cast_nonneg _)))
  have hcard1 : ∀ Y : Finset (Link ℤ), (Y.card : ℝ) ≤ P * Real.exp (c * (dOrigin Y : ℝ)) := fun Y =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg (dOrigin Y) : (0 : ℝ) ≤ _)]))) (hcard Y)
  constructor
  · refine (tsum_translates_le e
      (fun Y => ENNReal.ofReal ((1 + (dOrigin Y : ℝ)) ^ 9) * (2 * (ENNReal.ofReal (2 * β) * cn Y)))
      _ fun p => ?_).trans ?_
    · split_ifs with h
      · gcongr
        · have := sdiam_torusImage_le p.1 p.2
          exact_mod_cast this
        · rw [two_mul]
          exact add_le_add (hsD p 1 (by norm_num)) (hsD p 2 (by norm_num))
      · exact le_rfl
    · calc _ ≤ ∑' Y, ENNReal.ofReal (4 * β * P) * (ENNReal.ofReal (Real.exp (c * (dOrigin Y : ℝ))) * cn Y) := by
            refine ENNReal.tsum_le_tsum fun Y => ?_
            rw [card_term (by positivity),
              ← mul_assoc (ENNReal.ofReal (4 * β * P)), ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            calc (Y.card : ℝ) * (1 + (dOrigin Y : ℝ)) ^ 9 * (2 * (2 * β))
                = (Y.card : ℝ) * (1 + (dOrigin Y : ℝ)) ^ 9 * (4 * β) := by ring
              _ ≤ P * Real.exp (c * (dOrigin Y : ℝ)) * (4 * β) :=
                  mul_le_mul_of_nonneg_right (hcard Y) (by positivity)
              _ = _ := by ring
        _ = ENNReal.ofReal (4 * β * P) * ∑' Y, ENNReal.ofReal (Real.exp (c * (dOrigin Y : ℝ))) * cn Y :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (4 * β * P) * ENNReal.ofReal Cw := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
  · intro j hj
    refine (tsum_translates_le e (fun Y => ENNReal.ofReal (2 * β) * cn Y) _ fun p => ?_).trans ?_
    · split_ifs with h
      · exact hsD p j hj
      · exact le_rfl
    · calc _ ≤ ∑' Y, ENNReal.ofReal (2 * β * P) * (ENNReal.ofReal (Real.exp (c * (dOrigin Y : ℝ))) * cn Y) := by
            refine ENNReal.tsum_le_tsum fun Y => ?_
            rw [card_term2, ← mul_assoc (ENNReal.ofReal (2 * β * P)),
              ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            calc (Y.card : ℝ) * (2 * β) ≤ P * Real.exp (c * (dOrigin Y : ℝ)) * (2 * β) :=
                  mul_le_mul_of_nonneg_right (hcard1 Y) (by positivity)
              _ = _ := by ring
        _ = ENNReal.ofReal (2 * β * P) * ∑' Y, ENNReal.ofReal (Real.exp (c * (dOrigin Y : ℝ))) * cn Y :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (2 * β * P) * ENNReal.ofReal Cw := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]

end YMFlow.M1.Rows
