module

public import SigmaModel.Statements.Excess.Count

/-! Spectral concentration inequalities for CountDoublingStep, L7249–L7256. -/

public section

namespace SigmaModel.CountDoublingTools

/-- A nonnegative summable sequence bounded by one has a square sum bounded
both by its sum and by the square of its sum. -/
theorem square_sum {ι : Type*} {q : ι → ℝ} (hq : Summable q)
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) :
    (∑' i, q i ^ 2) ≤ ∑' i, q i ∧ (∑' i, q i ^ 2) ≤ (∑' i, q i) ^ 2 := by
  have hs : Summable (fun i => q i ^ 2) :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by
      simpa [pow_two] using mul_le_mul_of_nonneg_left (h1 i) (h0 i)) hq
  refine ⟨hs.tsum_le_tsum (fun i => by nlinarith [mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))])
    hq, ?_⟩
  rw [pow_two, ← tsum_mul_right]
  exact hs.tsum_le_tsum (fun i => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hq.le_tsum i (fun j _ => h0 j)) (h0 i))
    (hq.mul_right _)

/-- The scalar concentration inequality and its quadratic improvement. -/
theorem log_ratio_bounds {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hus : u ≤ s)
    (husq : u ≤ s ^ 2) :
    let J := 2 * Real.log (1 + s) - Real.log (1 + u)
    0 ≤ J ∧ s ≤ Real.exp J - 1 ∧
      (J ≤ 1 / 4 → 2 * Real.log (1 + u) ≤ 4 * J ^ 2) := by
  dsimp only
  let J := 2 * Real.log (1 + s) - Real.log (1 + u)
  have hlog : Real.log (1 + s) ≤ J := by
    have := Real.log_le_log (show 0 < 1 + u by linarith)
      (show 1 + u ≤ 1 + s by linarith)
    dsimp [J]
    linarith
  have hJ : 0 ≤ J := (Real.log_nonneg (by linarith)).trans hlog
  have he : s ≤ Real.exp J - 1 := by
    have := (Real.log_le_iff_le_exp (show 0 < 1 + s by linarith)).1 hlog
    linarith
  refine ⟨hJ, he, ?_⟩
  intro hj
  have he' := Real.abs_exp_sub_one_sub_id_le
    (show |J| ≤ 1 by rw [abs_of_nonneg hJ]; linarith)
  have he'' := (abs_le.mp (by simpa [abs_of_nonneg hJ] using he')).2
  have hsq : J ^ 2 ≤ J / 4 := by nlinarith [mul_nonneg hJ (sub_nonneg.mpr hj)]
  have hs' : s ≤ 5 / 4 * J := by linarith
  have hlogs := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
  have := pow_le_pow_left₀ hs hs' 2
  nlinarith

private theorem weight_mem {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (i : D.Index) :
    0 ≤ D.weight i ∧ D.weight i ≤ 1 :=
  ⟨div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le,
    (div_le_one D.norm_pos).2 (D.isEigenbasis i).1.2⟩

private theorem summable_weight {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) {t : ℝ}
    (ht : 2 ≤ t) : Summable fun i : {i : D.Index // i ≠ D.top} => D.weight i.val ^ t := by
  have h2 : Summable fun i => D.weight i ^ 2 := by
    simpa only [CountSpectrum.weight, div_pow] using D.summable_sq.div_const (‖D.operator‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (weight_mem D _).1 _) (fun i => ?_)
    (h2.subtype _)
  change _ ≤ D.weight i.val ^ 2
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (weight_mem D _).1 (weight_mem D _).2 (by norm_num)
    (by exact_mod_cast ht)

/-- Legal real-time excited sums satisfy the scalar concentration hypotheses. -/
theorem excited_bounds {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) {t : ℝ}
    (ht : 2 ≤ t) :
    0 ≤ D.excited t ∧ 0 ≤ D.excited (2 * t) ∧
    D.excited (2 * t) ≤ D.excited t ∧ D.excited (2 * t) ≤ D.excited t ^ 2 := by
  have h0 (i : {i : D.Index // i ≠ D.top}) : 0 ≤ D.weight i.val ^ t :=
    Real.rpow_nonneg (weight_mem D _).1 _
  have h1 (i : {i : D.Index // i ≠ D.top}) : D.weight i.val ^ t ≤ 1 :=
    Real.rpow_le_one (weight_mem D _).1 (weight_mem D _).2 (by linarith)
  have h := square_sum (summable_weight D ht) h0 h1
  have he : D.excited (2 * t) = ∑' i : {i : D.Index // i ≠ D.top}, (D.weight i.val ^ t) ^ 2 := by
    unfold CountSpectrum.excited
    congr 1
    funext i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (weight_mem D _).1]
    push_cast
    ring_nf
  rw [he]
  exact ⟨tsum_nonneg h0, tsum_nonneg fun _ => sq_nonneg _, h⟩

end SigmaModel.CountDoublingTools
