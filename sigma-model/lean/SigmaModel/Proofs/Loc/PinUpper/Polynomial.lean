module

public import SigmaModel.Proofs.Loc.Rough.Polynomial
import all SigmaModel.Proofs.Loc.Rough.Polynomial
import SigmaModel.Proofs.Drift.FiniteSide.Alignment

/-! Refined polynomial magnitude on the short-chord event for LocPinUpper (L3157).
The weighted estimate uses the short-path bounds of this repository's
`SigmaModel/Proofs/Loc/Rough/Polynomial.lean`. -/

public section

namespace SigmaModel.LocPinUpperAux

open Classical LocRough LocSiteSums

private theorem anchor_bound {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {C : ℝ} (ha : CoefBound a σ C) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    (o : G) (q : Config G n) {r : ℝ} (hr : 0 ≤ r) :
    |∑' d, a p.1 p.2 d * maskedPoly T sym r o d q| ≤ (4 * r ^ 2) ^ p.2 * C := by
  let α := σ p.1 p.2
  let W (d : Fin p.2 → Site 0 0 × Site 0 0) :=
    (∏ i, polyWeight α (d i).1 * polyWeight α (d i).2) +
      if p.2 = 1 then (∑ i, |dispInner (d i).1 (d i).2|) * polyWeight α (1, 0) ^ 2 else 0
  have hα : 0 ≤ α := (ha p hp).1.le
  have hW (d : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ W d := by
    unfold W polyWeight
    split_ifs <;> positivity
  have hweights (d : Fin p.2 → Site 0 0 × Site 0 0) : displacementProduct d +
      (if p.2 = 1 then ∑ i, |dispInner (d i).1 (d i).2| else 0) ≤ W d := by
    apply add_le_add
    · have hd := one_le_displacementProduct d
      exact (show displacementProduct d ≤ displacementProduct d ^ 3 by
        simpa using pow_le_pow_right₀ hd (show 1 ≤ 3 by decide)).trans
          (displacementProduct_cubed_le d hα)
    · split_ifs <;> try rfl
      exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (one_le_pow₀ (one_le_polyWeight hα _))
  let w (d : Fin p.2 → Site 0 0 × Site 0 0) := |a p.1 p.2 d| * W d
  have hw : Summable w := summable_of_sum_le (fun d => mul_nonneg (abs_nonneg _) (hW d))
    (ha p hp).2
  have hbound (d : Fin p.2 → Site 0 0 × Site 0 0) :
      ‖a p.1 p.2 d * maskedPoly T sym r o d q‖ ≤ (4 * r ^ 2) ^ p.2 * w d := by
    have hm : |maskedPoly T sym r o d q| ≤ (4 * r ^ 2) ^ p.2 * W d := by
      unfold maskedPoly
      dsimp only
      split_ifs with hs
      · exact (polyTerm_short _ _ _ _ hr hs).trans
          (mul_le_mul_of_nonneg_left (hweights d) (by positivity))
      · rw [abs_zero]
        exact mul_nonneg (by positivity) (hW d)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by dsimp [w]; ring)
  have hs := (hw.mul_left ((4 * r ^ 2) ^ p.2)).of_nonneg_of_le
    (fun d => norm_nonneg (a p.1 p.2 d * maskedPoly T sym r o d q)) hbound
  calc
    _ ≤ ∑' d, ‖a p.1 p.2 d * maskedPoly T sym r o d q‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hs
    _ ≤ ∑' d, (4 * r ^ 2) ^ p.2 * w d := hs.tsum_le_tsum hbound (hw.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hw.tsum_le_of_sum_le (ha p hp).2) (by positivity)

private theorem scaled_degree {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {b r : ℝ} (hb : 1 ≤ b) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : b * r ^ 4 ≤ b⁻¹ * Real.log b ^ 32)
    (hr2 : r ^ 2 ≤ b⁻¹ * Real.log b ^ 32) :
    b ^ ((p.2 : ℤ) - p.1) * (4 * r ^ 2) ^ p.2 ≤ 64 * (b⁻¹ * Real.log b ^ 32) := by
  have hr4 : r ^ 4 ≤ r ^ 2 := by nlinarith [pow_le_one₀ hr hr1 (n := 2)]
  have hx := mul_le_mul_of_nonneg_left hr4 (show 0 ≤ b by positivity)
  have hr6 : r ^ 6 ≤ r ^ 4 := by
    calc
      r ^ 6 = r ^ 4 * r ^ 2 := by ring
      _ ≤ r ^ 4 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr hr1)
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hbi := mul_le_mul_of_nonneg_left hr6 (show 0 ≤ b by positivity)
  have hir := mul_le_of_le_one_left (sq_nonneg r) hi
  have hnn : 0 ≤ b⁻¹ * Real.log b ^ 32 := by positivity
  simp [polyOrders] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> nlinarith only
    [h, hr2, hr4, hbi, hir, hnn]

theorem poly_short_bound {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {C b u r : ℝ} (ha : CoefBound a σ C) (hb : 1 ≤ b) (hlog : 1 ≤ Real.log b)
    (hr : r = (Real.sqrt b)⁻¹ * Real.log b ^ 8)
    (hr1 : r ≤ 1) (hru : r ≤ u) (q : Config G n)
    (hq : ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ r) :
    |T.polySum sym a b u q| ≤ 320 * C * Fintype.card G * (b⁻¹ * Real.log b ^ 32) := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hC : 0 ≤ C := by simpa using (ha (1, 2) (by simp [polyOrders])).2 ∅
  have hsq : r ^ 2 = b⁻¹ * Real.log b ^ 16 := by
    rw [hr, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  have h4 : b * r ^ 4 = b⁻¹ * Real.log b ^ 32 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hsq, mul_pow, ← pow_mul, mul_comm b,
      mul_assoc]
    have hb0 : b ≠ 0 := by positivity
    field_simp
  have h2 : r ^ 2 ≤ b⁻¹ * Real.log b ^ 32 := by
    rw [hsq]
    gcongr
    norm_num
  have hm (p : ℕ × ℕ) (o : G) (d : Fin p.2 → Site 0 0 × Site 0 0) :
      maskedPoly T sym u o d q = maskedPoly T sym r o d q := by
    have hs : IsShort r (polyGraphOn sym d (toPlane (T.lift o))) (T.extend q) := by
      intro e _
      rw [DriftFiniteSide.extended_bondDiff]
      exact hq _
    have hs' : IsShort u (polyGraphOn sym d (toPlane (T.lift o))) (T.extend q) :=
      fun e he => (hs e he).trans hru
    simp [maskedPoly, hs, hs']
  change |∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * ∑ o : G,
    ∑' d, a p.1 p.2 d * maskedPoly T sym u o d q| ≤ _
  simp_rw [hm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ polyOrders, ∑ _ : G, 64 * (b⁻¹ * Real.log b ^ 32) * C := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
      rw [abs_mul, abs_of_nonneg (zpow_nonneg (by positivity) _)]
      calc
        _ ≤ b ^ ((p.2 : ℤ) - p.1) * ((4 * r ^ 2) ^ p.2 * C) :=
          mul_le_mul_of_nonneg_left (anchor_bound T sym ha hp o q hr0) (by positivity)
        _ = (b ^ ((p.2 : ℤ) - p.1) * (4 * r ^ 2) ^ p.2) * C := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (scaled_degree hp hb hr0 hr1 h4.le h2) hC
    _ = _ := by
      have hcard : polyOrders.card = 5 := by decide
      simp only [Finset.sum_const, hcard, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end SigmaModel.LocPinUpperAux
