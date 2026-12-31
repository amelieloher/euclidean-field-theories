module

public import YMFlow.M2.Proofs.SmallBall.Group
public import YMFlow.Defs.Measure
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Group.Measure
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.SUChart.SUChart02

/-!
# SmallBall, helper: the Haar measure of a small ball of `SU(N)`

The Haar measure is left invariant, so all balls `{V : fd V W < s}` have the same measure. The cells
`(⌊Re V_ij/η⌋, ⌊Im V_ij/η⌋)_{ij}`, `η = s/(2N)`, cover `SU(N)`; each has `fd`-diameter `< s`, and there are
at most `(10N/s)^{2N²}` of them. Hence `haar{fd · 1 < s} ≥ (s/(10N))^{2N²}` (a polynomial bound, which
replaces the third fact of Statement 2.8 in the proof of Lemma 7.6).
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius ENNReal

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ}

/-- All balls have the measure of the ball at `1`. -/
theorem haar_ball_eq (W : SU N) (s : ℝ) :
    haarSU N {V | fd V W < s} = haarSU N {V | fd V 1 < s} := by
  have : {V : SU N | fd V W < s} = (fun V => W⁻¹ * V) ⁻¹' {V | fd V 1 < s} := by
    ext V
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [← fd_mul_left W⁻¹ V W, inv_mul_cancel]
  rw [this, measure_preimage_mul]

/-- The cell of `V`. -/
def cell (η : ℝ) (V : SU N) : Fin N → Fin N → ℤ × ℤ :=
  fun i j => (⌊(Lib.SUChart.mat V i j).re / η⌋, ⌊(Lib.SUChart.mat V i j).im / η⌋)

theorem fd_lt_of_cell_eq (hN : 0 < N) {s : ℝ} (hs : 0 < s) {V W : SU N}
    (h : cell (s / (2 * N)) V = cell (s / (2 * N)) W) : fd V W < s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set η := s / (2 * N) with hη
  have hη0 : 0 < η := by positivity
  have hent : ∀ i j, ‖(Lib.SUChart.mat V - Lib.SUChart.mat W) i j‖ < 2 * η := by
    intro i j
    have h1 := congrFun (congrFun h i) j
    simp only [cell, Prod.mk.injEq] at h1
    have hre := Int.abs_sub_lt_one_of_floor_eq_floor h1.1
    have him := Int.abs_sub_lt_one_of_floor_eq_floor h1.2
    rw [← sub_div, abs_div, abs_of_pos hη0, div_lt_one hη0] at hre him
    calc ‖(Lib.SUChart.mat V - Lib.SUChart.mat W) i j‖ ≤ |((Lib.SUChart.mat V - Lib.SUChart.mat W) i j).re| + |((Lib.SUChart.mat V - Lib.SUChart.mat W) i j).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ < η + η := by
          simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
          exact add_lt_add hre him
      _ = 2 * η := by ring
  have hsum : ∑ i, ∑ j, ‖(Lib.SUChart.mat V - Lib.SUChart.mat W) i j‖ ^ 2 < s ^ 2 := by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩
    calc ∑ i, ∑ j, ‖(Lib.SUChart.mat V - Lib.SUChart.mat W) i j‖ ^ 2 < ∑ _i : Fin N, ∑ _j : Fin N, (2 * η) ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
          refine Finset.sum_lt_sum_of_nonempty hne fun j _ => ?_
          exact pow_lt_pow_left₀ (hent i j) (norm_nonneg _) two_ne_zero
      _ = s ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hη]
          field_simp
  unfold fd
  rw [Matrix.frobenius_norm_def]
  calc (∑ i, ∑ j, ‖(Lib.SUChart.mat V - Lib.SUChart.mat W) i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < (s ^ 2) ^ (1 / 2 : ℝ) := by
        refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
        simpa only [Real.rpow_two] using hsum
    _ = s := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]

theorem cell_mem (η : ℝ) (hη : 0 < η) (V : SU N) :
    cell η V ∈ Fintype.piFinset fun _ : Fin N => Fintype.piFinset fun _ : Fin N =>
      Finset.Icc (-⌈1 / η⌉) ⌈1 / η⌉ ×ˢ Finset.Icc (-⌈1 / η⌉) ⌈1 / η⌉ := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  have hb : ∀ x : ℝ, |x| ≤ 1 → -⌈1 / η⌉ ≤ ⌊x / η⌋ ∧ ⌊x / η⌋ ≤ ⌈1 / η⌉ := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    constructor
    · rw [← Int.floor_neg]
      exact Int.floor_le_floor (by rw [← neg_div]; exact div_le_div_of_nonneg_right h1 hη.le)
    · exact (Int.floor_le_floor (div_le_div_of_nonneg_right h2 hη.le)).trans (Int.floor_le_ceil _)
  simp only [Fintype.mem_piFinset, Finset.mem_product, Finset.mem_Icc]
  intro i j
  have he : ‖(Lib.SUChart.mat V) i j‖ ≤ 1 := entry_norm_bound_of_unitary hU i j
  exact ⟨hb _ ((Complex.abs_re_le_norm _).trans he), hb _ ((Complex.abs_im_le_norm _).trans he)⟩

/-- **The Haar measure of a small ball**: `haar{fd · 1 < s} ≥ (s/(10N))^{2N²}` for `0 < s ≤ 1`. -/
theorem haar_ball_ge (hN : 0 < N) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal ((s / (10 * N)) ^ (2 * N ^ 2)) ≤ haarSU N {V | fd V 1 < s} := by
  haveI := isProbabilityMeasure_haarSU N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set η := s / (2 * N) with hη
  have hη0 : 0 < η := by positivity
  set M := ⌈1 / η⌉ with hM
  set T : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M with hT
  set S := Fintype.piFinset fun _ : Fin N => Fintype.piFinset fun _ : Fin N => T with hS
  -- every cell has measure at most that of the ball
  have hcell : ∀ k, haarSU N (cell η ⁻¹' {k}) ≤ haarSU N {V | fd V 1 < s} := by
    intro k
    by_cases hk : (cell η ⁻¹' {k}).Nonempty
    · obtain ⟨W, hW⟩ := hk
      rw [← haar_ball_eq W s]
      refine measure_mono fun V hV => ?_
      exact fd_lt_of_cell_eq hN hs (hV.trans hW.symm)
    · rw [Set.not_nonempty_iff_eq_empty.1 hk, measure_empty]; exact bot_le
  have hcover : (1 : ℝ≥0∞) ≤ (S.card : ℝ≥0∞) * haarSU N {V | fd V 1 < s} := by
    calc (1 : ℝ≥0∞) = haarSU N Set.univ := measure_univ.symm
      _ ≤ haarSU N (⋃ k ∈ S, cell η ⁻¹' {k}) := measure_mono fun V _ =>
          Set.mem_biUnion (cell_mem η hη0 V) rfl
      _ ≤ ∑ k ∈ S, haarSU N (cell η ⁻¹' {k}) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ S, haarSU N {V | fd V 1 < s} := Finset.sum_le_sum fun k _ => hcell k
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the number of cells
  have hM0 : (0 : ℤ) ≤ M := by positivity
  have hMr : (M : ℝ) ≤ 1 / η + 1 := (Int.ceil_lt_add_one _).le
  have hcardT : (T.card : ℝ) = (2 * M + 1) ^ 2 := by
    rw [hT, Finset.card_product, Int.card_Icc]
    have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by congr 1; ring
    rw [this, Nat.cast_mul]
    have h2 : (((2 * M + 1 : ℤ)).toNat : ℝ) = 2 * M + 1 := by
      have : ((((2 * M + 1 : ℤ)).toNat : ℤ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by linarith)]
      rw [Int.cast_natCast] at this
      rw [this]; push_cast; ring
    rw [h2]; ring
  have hcardS : (S.card : ℝ) = (T.card : ℝ) ^ (N * N) := by
    rw [hS, Fintype.card_piFinset]
    simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [← pow_mul]
  have hA : 2 * (M : ℝ) + 1 ≤ 10 * N / s := by
    have h1 : 1 / η = 2 * N / s := by rw [hη]; field_simp
    have h3 : 3 ≤ 6 * N / s := by
      rw [le_div_iff₀ hs]; nlinarith
    rw [h1] at hMr
    have : 10 * (N : ℝ) / s = 2 * (2 * N / s) + 6 * N / s := by ring
    rw [this]; linarith
  have hS_le : (S.card : ℝ) ≤ (10 * N / s) ^ (2 * N ^ 2) := by
    rw [hcardS, hcardT, ← pow_mul]
    have : 2 * (N * N) = 2 * N ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) hA _
  have hSpos : (0 : ℝ) < S.card := by
    have : 0 < S.card := Finset.card_pos.2 ⟨_, cell_mem η hη0 1⟩
    exact_mod_cast this
  have hinv : (S.card : ℝ≥0∞)⁻¹ ≤ haarSU N {V | fd V 1 < s} := by
    rw [ENNReal.inv_le_iff_le_mul (fun h => by simp at h) (fun _ => by
      intro h; rw [h, mul_zero] at hcover; exact absurd hcover (by simp))]
    exact hcover
  refine le_trans ?_ hinv
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hSpos]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_pow, ← one_div]
  have hpos : (0 : ℝ) < (10 * N) ^ (2 * N ^ 2) := by positivity
  rw [div_le_div_iff₀ hpos hSpos, one_mul]
  calc s ^ (2 * N ^ 2) * (S.card : ℝ) ≤ s ^ (2 * N ^ 2) * (10 * N / s) ^ (2 * N ^ 2) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = (10 * N) ^ (2 * N ^ 2) := by
        rw [← mul_pow]; congr 1; field_simp

end YMFlow.M2.Proofs.SmallBall
