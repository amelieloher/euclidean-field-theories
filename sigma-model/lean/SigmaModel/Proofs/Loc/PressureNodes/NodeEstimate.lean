module

public import SigmaModel.Statements.Loc.PinnedPressure

/-! LocPressureNodes, cancellation of the volume and Gaussian terms (L3154–L3179, L3209). -/

public section

namespace SigmaModel.LocPressureNodes

private theorem pin_identity (n t w : ℕ) [NeZero t] [NeZero w] {b : ℝ} (hb : 0 < b)
    (κ : Lattice → ℝ) :
    locPinnedLog n b κ t w - (t : ℝ) * w * locGaussianBulk n b (locAverageLog κ) =
      locPressureRef n b t w - ((n : ℝ) - 1) / 2 *
        (locReducedLog κ t w - (t : ℝ) * w * locAverageLog κ -
          2 * Real.log t - locRectShape ((t : ℝ) / w)) := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast NeZero.pos t
  have hw : 0 < (w : ℝ) := by exact_mod_cast NeZero.pos w
  have hp : 0 < 2 * Real.pi := by positivity
  unfold locPinnedLog locGaussianBulk locPressureRef locPressureShape
  dsimp only
  rw [Real.log_div hp.ne' hb.ne', Real.log_mul ht.ne' hw.ne',
    Real.log_mul hp.ne' (div_pos ht hw).ne', Real.log_div ht.ne' hw.ne']
  ring

/-- Combining the pinned partition, bulk pressure and determinant errors at one node. -/
theorem node_error (n t w : ℕ) [NeZero t] [NeZero w] (κ : Lattice → ℝ)
    {b v p Z ePin eBulk eDet : ℝ} (hb : 0 < b)
    (hp : |Z - ((t : ℝ) * w * v + locPinnedLog n b κ t w)| ≤ ePin)
    (hq : |p - (v + locGaussianBulk n b (locAverageLog κ))| ≤ eBulk)
    (hd : |locReducedLog κ t w - (t : ℝ) * w * locAverageLog κ -
      2 * Real.log t - locRectShape ((t : ℝ) / w)| ≤ eDet) :
    |Z - (t : ℝ) * w * p - locPressureRef n b t w| ≤
      ePin + (t : ℝ) * w * eBulk + |((n : ℝ) - 1) / 2| * eDet := by
  let a := (t : ℝ) * w
  let d := ((n : ℝ) - 1) / 2
  let D := locReducedLog κ t w - a * locAverageLog κ -
    2 * Real.log t - locRectShape ((t : ℝ) / w)
  have he : Z - a * p - locPressureRef n b t w =
      (Z - (a * v + locPinnedLog n b κ t w)) -
        a * (p - (v + locGaussianBulk n b (locAverageLog κ))) - d * D := by
    have h := pin_identity n t w hb κ
    dsimp [a, d, D]
    linarith only [h]
  rw [he]
  calc
    _ ≤ |Z - (a * v + locPinnedLog n b κ t w)| +
        |a * (p - (v + locGaussianBulk n b (locAverageLog κ)))| + |d * D| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ a by positivity), abs_mul]
      exact add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left hq (by positivity)))
        (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

/-- The same cancellation in microscopic units, for a rectangle at observation depth i. -/
theorem node_error_rect {n L i T W E : ℕ} [NeZero L] [NeZero T] [NeZero W]
    (κ : Lattice → ℝ) {β p b v C D : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : |Real.log (partitionFn β (towerSide L T i 0) (towerSide L W i 0) n) -
      ((T : ℝ) * W * v + locPinnedLog n b κ T W)| ≤ C * T * W * b⁻¹ * Real.log b ^ E)
    (hq : |(L : ℝ) ^ (2 * i) * p - (v + locGaussianBulk n b (locAverageLog κ))| ≤
      C * b⁻¹ * Real.log b ^ E)
    (hd : |locReducedLog κ T W - (T : ℝ) * W * locAverageLog κ -
      2 * Real.log T - locRectShape ((T : ℝ) / W)| ≤ D / (W : ℝ) ^ 2) :
    |excess n β p (towerSide L T i 0) (towerSide L W i 0) -
      locPressureRef n b (towerSide L T i 0) (towerSide L W i 0)| ≤
      (2 * C + |((n : ℝ) - 1) / 2| * D) *
        ((T : ℝ) * W * b⁻¹ * Real.log b ^ E + (W : ℝ)⁻¹ ^ 2) := by
  have h := node_error n T W κ (zero_lt_one.trans_le hb) hp hq hd
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hW : 0 < (W : ℝ) := by exact_mod_cast NeZero.pos W
  have harea : (towerSide L T i 0 : ℝ) * (towerSide L W i 0 : ℝ) * p =
      (T : ℝ) * W * ((L : ℝ) ^ (2 * i) * p) := by
    simp only [towerSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow, pow_mul]
    ring
  have hratio : (towerSide L T i 0 : ℝ) / (towerSide L W i 0 : ℝ) = (T : ℝ) / W := by
    simp only [towerSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow]
    field_simp
  unfold excess
  rw [harea]
  have href : locPressureRef n b (towerSide L T i 0) (towerSide L W i 0) =
      locPressureRef n b T W := by unfold locPressureRef; rw [hratio]
  rw [href]
  refine h.trans ?_
  let x := (T : ℝ) * W * b⁻¹ * Real.log b ^ E
  let y := (W : ℝ)⁻¹ ^ 2
  let d := |((n : ℝ) - 1) / 2|
  have hx : 0 ≤ x := by dsimp [x]; positivity [Real.log_nonneg hb]
  have hy : 0 ≤ y := by positivity
  have he : C * T * W * b⁻¹ * Real.log b ^ E +
      (T : ℝ) * W * (C * b⁻¹ * Real.log b ^ E) +
        d * (D / (W : ℝ) ^ 2) = 2 * C * x + d * D * y := by
    dsimp [x, y]
    rw [div_eq_mul_inv, inv_pow]
    ring
  change _ ≤ (2 * C + d * D) * (x + y)
  rw [he]
  nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (((n : ℝ) - 1) / 2)) hD) hx,
    mul_nonneg hC hy]

end SigmaModel.LocPressureNodes
