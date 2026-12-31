module

public import SigmaModel.Statements.Point.Tail
public import SigmaModel.Proofs.Excess.HilbertSchmidt.RowKernel

/-! Arithmetic, normalized spectral cap and partition bounds for PointTailShorten
(L7813, L7827–L7829). -/

public section

namespace SigmaModel.PointTailShorten

open ExcessHilbertSchmidt

/-- The weak length exceeds one for inverse temperatures at least one. -/
theorem weak_length_ge_one {n : ℕ} (hn : 3 ≤ n) {β : ℝ} (hβ : 1 ≤ β) :
    1 ≤ rBeta n β := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [rBeta, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  unfold logLength
  apply div_nonneg _ (by linarith)
  have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (show 0 ≤ β by linarith)
  linarith [Real.log_le_sub_one_of_pos (show 0 < β by linarith)]

/-- The side remaining after deleting twice the integer quarter separation is legal. -/
theorem shortened_side_arithmetic (R k : ℕ) (hR : 3 ≤ R) (hk : 2 * k ≤ R) :
    3 ≤ R - 2 * (k / 4) ∧ 3 * R ≤ 4 * (R - 2 * (k / 4)) ∧
      2 * (k - k / 4) ≤ R - 2 * (k / 4) := by omega

private theorem weight_mem {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (i : D.Index) :
    0 ≤ D.weight i ∧ D.weight i ≤ 1 :=
  ⟨div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le,
   (div_le_one D.norm_pos).mpr (D.isEigenbasis i).1.2⟩

/-- A loss of at most one deleted row from rounding is absorbed in the prefactor.
Below the large-side threshold contraction alone gives the same estimate. -/
theorem removed_weight_bound {n w : ℕ} {β r c R₀ : ℝ}
    (D : CountSpectrum n β w) (hr : 1 ≤ r) (hc : 0 < c) (hR₀ : 0 < R₀)
    (d k : ℕ) (hd : d ≤ 2 * k) (hk : 2 * k ≤ w)
    (hgap : R₀ * r ≤ w → ∀ i, i ≠ D.top → D.weight i ≤ Real.exp (-c / r))
    (i j : D.Index) (hij : i ≠ D.top ∨ j ≠ D.top) :
    D.weight i ^ (k / 4) * D.weight j ^ (k / 4) ≤
      Real.exp (c + c * R₀ / 8) * Real.exp (-((c / 8) * d / r)) := by
  have hrp : 0 < r := by linarith
  have hi := weight_mem D i
  have hj := weight_mem D j
  let m := k / 4
  have hm : (d : ℝ) / 8 - 1 ≤ m := by
    have h : d ≤ 8 * (k / 4) + 8 := by omega
    have h' : (d : ℝ) ≤ 8 * ((k / 4 : ℕ) : ℝ) + 8 := by exact_mod_cast h
    dsimp [m]
    linarith
  change D.weight i ^ m * D.weight j ^ m ≤ _
  rw [← Real.exp_add]
  by_cases hlarge : R₀ * r ≤ (w : ℝ)
  · have hprod : D.weight i ^ m * D.weight j ^ m ≤ Real.exp (-c / r) ^ m := by
      rcases hij with hi' | hj'
      · exact (mul_le_of_le_one_right (pow_nonneg hi.1 _) (pow_le_one₀ hj.1 hj.2))
          |>.trans (pow_le_pow_left₀ hi.1 (hgap hlarge i hi') _)
      · exact (mul_le_of_le_one_left (pow_nonneg hj.1 _) (pow_le_one₀ hi.1 hi.2))
          |>.trans (pow_le_pow_left₀ hj.1 (hgap hlarge j hj') _)
    refine hprod.trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hm hc.le
    have h2 : c ≤ c * r := by nlinarith
    have h3 : 0 ≤ c * R₀ / 8 * r := by positivity
    -- Multiply the desired exponent inequality by the positive length.
    apply sub_nonneg.mp
    have hineq : 0 ≤ (c + c * R₀ / 8 + -((c / 8) * d / r) -
        (m : ℝ) * (-c / r)) * r := by
      field_simp
      nlinarith
    exact nonneg_of_mul_nonneg_left hineq hrp
  · have hprod : D.weight i ^ m * D.weight j ^ m ≤ 1 := by
      exact (mul_le_of_le_one_right (pow_nonneg hi.1 _) (pow_le_one₀ hj.1 hj.2)).trans
        (pow_le_one₀ hi.1 hi.2)
    refine hprod.trans ?_
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hdw : (d : ℝ) ≤ w := by exact_mod_cast (hd.trans hk)
    have hdiv : (d : ℝ) / r ≤ R₀ := (div_le_iff₀ hrp).2 (by linarith)
    have := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ c / 8 by positivity)
    rw [← mul_div_assoc] at this
    nlinarith

/-- Convert the normalized removed-power bound to the actual row eigenvalues. -/
theorem eigenvalue_removed_bound {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (m : ℕ) (B : ℝ) (i j : D.Index)
    (h : D.weight i ^ m * D.weight j ^ m ≤ B) :
    D.eigenvalue i ^ m * D.eigenvalue j ^ m ≤ ‖D.operator‖ ^ (2 * m) * B := by
  have he (p : D.Index) : D.eigenvalue p = ‖D.operator‖ * D.weight p := by
    unfold CountSpectrum.weight
    field_simp [D.norm_pos.ne']
  calc
    _ = ‖D.operator‖ ^ (2 * m) * (D.weight i ^ m * D.weight j ^ m) := by
      rw [he i, he j, mul_pow, mul_pow, two_mul, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg D.norm_pos.le _)

/-- The ratio of the two partition functions after the removed powers are
restored is bounded by the normalized trace on the shorter rectangle. -/
theorem partition_ratio {n w : ℕ} {β : ℝ} (hn : 3 ≤ n) (hβ : 0 < β)
    [NeZero w] (hw : 3 ≤ w) (D : CountSpectrum n β w) (t R m : ℕ)
    [NeZero t] [NeZero R] (ht : 3 ≤ t) (hR : 3 ≤ R) (hside : t + 2 * m = R)
    (C : ℝ) (hC : 0 ≤ C) (htrace : 1 + D.excited (t : ℝ) ≤ C) :
    ‖D.operator‖ ^ (2 * m) * partitionFn β t w n ≤ C * partitionFn β R w n := by
  have ht' := partition_div_norm_pow hn hβ hw D t ht
  have hR' := partition_div_norm_pow hn hβ hw D R hR
  have hnon : 0 ≤ D.excited (R : ℝ) := by
    apply tsum_nonneg
    intro i
    exact Real.rpow_nonneg (weight_mem D i.val).1 _
  have hZt : partitionFn β t w n ≤ C * ‖D.operator‖ ^ t :=
    (div_le_iff₀ (pow_pos D.norm_pos _)).1 (ht'.trans_le htrace)
  have hZR : ‖D.operator‖ ^ R ≤ partitionFn β R w n := by
    have h : 1 ≤ partitionFn β R w n / ‖D.operator‖ ^ R := by rw [hR']; linarith
    simpa only [one_mul] using (le_div_iff₀ (pow_pos D.norm_pos _)).1 h
  calc
    _ ≤ ‖D.operator‖ ^ (2*m) * (C * ‖D.operator‖ ^ t) :=
      mul_le_mul_of_nonneg_left hZt (pow_nonneg D.norm_pos.le _)
    _ = C * ‖D.operator‖ ^ R := by rw [← hside, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZR hC

end SigmaModel.PointTailShorten
