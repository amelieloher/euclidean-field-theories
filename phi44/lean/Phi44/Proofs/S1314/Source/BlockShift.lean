module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S7.Reference
import Phi44.Proofs.S1314.TwoGrad.BlockEnergy
import Phi44.Proofs.S1314.TwoGrad.ProfileBoundary
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.MeanMap
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-! The boundary layer estimate for translated block indicators in Step 3
of Lemma 13.4 (paper line 4609). -/

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.Source

open TwoGrad (blockPoint blockPoint_bijective inBlock_iff_coordinates card_boundary_layer)

private theorem blockPoint_axial {k N : ℕ} [NeZero N] (hN : 1 < N)
    (r : ℕ) (y : TorusSite N) (t : Fin 4 → Fin (k + 1)) (l : Fin 4)
    (m : ℕ) (hm : m ≤ k + 1) :
    let a := (t l).val + m
    let j := if a < k + 1 then y else y + unitSite l
    blockPoint r j (Function.update t l ⟨a % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
      blockPoint r y t + m • unitSite l := by
  intro a j
  have ht := (t l).isLt
  have hm' : a < 2 * (k + 1) := by dsimp [a]; omega
  have hred (q : ℕ) :
      (↑(q % N * (k + 1)) : ZMod ((k + 1) * N)) = ↑(q * (k + 1)) := by
    rw [Nat.mul_comm (q % N), ← Nat.mul_mod_mul_left, ZMod.natCast_mod, Nat.mul_comm (k + 1) q]
  funext i
  rcases eq_or_ne i l with rfl | hi
  · have hstep : (m • (unitSite i : TorusSite ((k + 1) * N))) i = (m : ZMod ((k + 1) * N)) := by
      simp only [Pi.smul_apply, unitSite, Pi.single_eq_same, nsmul_one]
    rw [Pi.add_apply, hstep]
    by_cases ha : a < k + 1
    · simp only [j, ite_eq_left ha, blockPoint, Function.update_self, Nat.mod_eq_of_lt ha]
      dsimp [a]
      push_cast
      ring
    · have hmod : a % (k + 1) = a - (k + 1) := by
        rw [Nat.mod_eq_sub_mod (le_of_not_gt ha), Nat.mod_eq_of_lt (by omega)]
      have hnext : ((y + (unitSite i : TorusSite N)) i).val = ((y i).val + 1) % N := by
        simp only [Pi.add_apply, unitSite, Pi.single_eq_same, ZMod.val_add, ZMod.val_one'' hN.ne']
      simp only [j, ite_eq_right ha, blockPoint, Function.update_self, hmod, hnext]
      rw [Nat.cast_add, hred, Nat.cast_sub (le_of_not_gt ha)]
      dsimp [a]
      push_cast
      ring
  · have hstep : (m • (unitSite l : TorusSite ((k + 1) * N))) i = 0 := by
      simp only [Pi.smul_apply, unitSite, Pi.single_eq_of_ne hi, smul_zero]
    rw [Pi.add_apply, hstep, add_zero]
    have hj : j i = y i := by
      by_cases ha : a < k + 1 <;> simp [j, ha, unitSite, hi]
    simp only [blockPoint, Function.update_of_ne hi, hj]

/-- Lift the coarse vector by the transpose of the normalized, unsmoothed
block average, with the same normalization as the rows of B_j. -/
@[expose] public noncomputable def indicatorLift {s N : ℕ} [NeZero N] (u : TorusSite N → ℂ) (x : TorusSite (s * N)) : ℂ :=
  ∑ y, (((s : ℝ) * blockAvg s N y x : ℝ) : ℂ) * u y

private theorem indicator_at {k N r : ℕ} [NeZero N] (hr : k = 2 * r)
    (u : TorusSite N → ℂ) (y : TorusSite N) (t : Fin 4 → Fin (k + 1)) :
    indicatorLift u (blockPoint r y t) = ((k + 1 : ℕ) : ℂ) ^ (-2 : ℤ) * u y := by
  classical
  unfold indicatorLift
  rw [Finset.sum_eq_single y]
  · have hmem : inBlock (k + 1) y (blockPoint r y t) :=
      (inBlock_iff_coordinates hr _ _).mpr ⟨t, rfl⟩
    simp only [blockAvg, Matrix.of_apply, hmem, ite_true, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    congr 1
    have hs : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [_root_.zpow_neg, zpow_ofNat]
    field_simp
  · intro z _ hzy
    have hn : ¬inBlock (k + 1) z (blockPoint r y t) := by
      intro hz
      obtain ⟨v, hv⟩ := (inBlock_iff_coordinates hr _ _).mp hz
      exact hzy (congrArg Prod.fst ((blockPoint_bijective r).1 (a₁ := (z, v)) (a₂ := (y, t)) hv))
    simp only [blockAvg, Matrix.of_apply, hn, ite_false, mul_zero, Complex.ofReal_zero, zero_mul]
  · simp

private theorem norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith only [h, sq_nonneg (‖a‖ - ‖b‖)]

/-- Translating the normalized block indicators axially by m changes their
lifting operator by at most √(32m/s) in Euclidean operator norm. -/
public theorem indicatorLift_shift_sq {k N r : ℕ} [NeZero N] (hN : 1 < N) (hr : k = 2 * r)
    (m : ℕ) (hm : m ≤ k + 1) (l : Fin 4) (u : TorusSite N → ℂ) :
    ∑ x, ‖indicatorLift (s := k + 1) u (x + m • unitSite l) - indicatorLift u x‖ ^ 2 ≤
      (32 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) * ∑ y, ‖u y‖ ^ 2 := by
  classical
  let s := k + 1
  let K : ℂ := ((s : ℕ) : ℂ) ^ (-2 : ℤ)
  let edge : Finset (Fin 4 → Fin s) :=
    Finset.univ.filter fun t => ∃ i, (t i).val < m ∨ s - 1 - (t i).val < m
  have hc : edge.card ≤ 8 * m * s ^ 3 := card_boundary_layer s m
  let e : (TorusSite N × (Fin 4 → Fin s)) ≃ TorusSite (s * N) :=
    Equiv.ofBijective (fun z => blockPoint r z.1 z.2) (blockPoint_bijective r)
  calc
    _ = ∑ y : TorusSite N, ∑ t : Fin 4 → Fin s,
        ‖indicatorLift u (blockPoint r y t + m • unitSite l) - indicatorLift u (blockPoint r y t)‖ ^ 2 := by
      rw [← e.sum_comp (fun x => ‖indicatorLift u (x + m • unitSite l) - indicatorLift u x‖ ^ 2),
        Fintype.sum_prod_type]
      rfl
    _ ≤ ∑ y : TorusSite N, ∑ t : Fin 4 → Fin s,
        if t ∈ edge then ‖K‖ ^ 2 * (2 * (‖u (y + unitSite l)‖ ^ 2 + ‖u y‖ ^ 2)) else 0 := by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro t _
      rw [← blockPoint_axial hN r y t l m hm, indicator_at hr, indicator_at hr]
      split_ifs with ha hmem hmem
      · simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        positivity
      · simp
      · change ‖K * u (y + unitSite l) - K * u y‖ ^ 2 ≤ _
        rw [← mul_sub, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left (norm_sub_sq_le _ _) (sq_nonneg _)
      · exfalso
        apply hmem
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨l, Or.inr (by dsimp only [s]; omega)⟩⟩
    _ = (edge.card : ℝ) * ‖K‖ ^ 2 * (4 * ∑ y, ‖u y‖ ^ 2) := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      have hShift : ∑ y, ‖u (y + unitSite l)‖ ^ 2 = ∑ y, ‖u y‖ ^ 2 :=
        Equiv.sum_comp (Equiv.addRight (unitSite l : TorusSite N)) (fun y => ‖u y‖ ^ 2)
      rw [hShift, Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    _ ≤ _ := by
      have hh : (edge.card : ℝ) ≤ 8 * (m : ℝ) * (s : ℝ) ^ 3 := by exact_mod_cast hc
      have hK : ‖K‖ ^ 2 = ((s : ℝ) ^ 4)⁻¹ := by
        dsimp only [K]
        rw [norm_zpow, Complex.norm_natCast, _root_.zpow_neg, zpow_ofNat, inv_pow, ← pow_mul]
      rw [hK]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)).trans_eq ?_
      change _ = (32 * (m : ℝ) / (s : ℝ)) * _
      have hs : (s : ℝ) ≠ 0 := by dsimp [s]; positivity
      field_simp
      ring

private theorem smoothing_convolution {N : ℕ} [NeZero N] : IsConvolution (smoothing N) := by
  intro a x y
  have hp (i : Fin 4) : y + a = x + a + unitSite i ↔ y = x + unitSite i := by
    rw [add_right_comm, add_left_inj]
  have hm (i : Fin 4) : y + a = x + a - unitSite i ↔ y = x - unitSite i := by
    rw [sub_eq_add_neg, add_right_comm, add_left_inj, ← sub_eq_add_neg]
  simp only [smoothing, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, laplacian,
    Matrix.of_apply, add_left_inj, hp, hm]

private theorem smoothing_norm_le {N : ℕ} [NeZero N] : ‖smoothing N‖ ≤ 1 := by
  have hP := (referenceMatricesPosDef N).1.posSemidef
  apply TwoGrad.norm_of_positive_le (smoothing N) 1 zero_le_one hP.nonneg
  rw [map_one, ← sub_nonneg]
  have hL : 1 - smoothing N = (64 : ℝ)⁻¹ • (-laplacian N) := by
    rw [smoothing, sub_add_cancel_left, smul_neg]
  rw [hL, Matrix.nonneg_iff_posSemidef]
  have hH := hP.isHermitian
  rw [smoothing] at hH
  have h := hH.sub (Matrix.isHermitian_one : (1 : Matrix (TorusSite N) (TorusSite N) ℝ).IsHermitian)
  rw [add_sub_cancel_left] at h
  have hLh : (-laplacian N).IsHermitian := by
    simpa only [smul_smul, show (-64 : ℝ) * (64 : ℝ)⁻¹ = -1 by norm_num, neg_one_smul] using
      h.smul (IsSelfAdjoint.all (-64 : ℝ))
  exact (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hLh fun f => by
    rw [star_trivial, TwoGrad.torusEnergy]
    positivity).smul (by norm_num)

private theorem smoothed_shift_eq {N : ℕ} [NeZero N] (v : TorusSite N → ℂ) (a x : TorusSite N) :
    (∑ z, (smoothing N (x + a) z : ℂ) * v z) - (∑ z, (smoothing N x z : ℂ) * v z) =
      ∑ z, (smoothing N x z : ℂ) * (v (z + a) - v z) := by
  have hz : (∑ z, (smoothing N (x + a) z : ℂ) * v z) =
      ∑ z, (smoothing N x z : ℂ) * v (z + a) := by
    calc
      _ = ∑ z, (smoothing N (x + a) (z + a) : ℂ) * v (z + a) :=
        (Equiv.sum_comp (Equiv.addRight a) (fun z => (smoothing N (x + a) z : ℂ) * v z)).symm
      _ = _ := Finset.sum_congr rfl fun z _ => by rw [smoothing_convolution a x z]
  simp only [hz, mul_sub, Finset.sum_sub_distrib]

/-- Smoothing the indicator profiles preserves the translation estimate. -/
public theorem smoothedIndicatorLift_shift_sq {k N r : ℕ} [NeZero N] (hN : 1 < N)
    (hr : k = 2 * r) (m : ℕ) (hm : m ≤ k + 1) (l : Fin 4) (u : TorusSite N → ℂ) :
    let v := indicatorLift (s := k + 1) u
    let V : TorusSite ((k + 1) * N) → ℂ := fun x => ∑ z, (smoothing _ x z : ℂ) * v z
    ∑ x, ‖V (x + m • unitSite l) - V x‖ ^ 2 ≤
      (32 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) * ∑ y, ‖u y‖ ^ 2 := by
  intro v V
  change (∑ x, ‖(∑ z, (smoothing _ (x + m • unitSite l) z : ℂ) * v z) -
    (∑ z, (smoothing _ x z : ℂ) * v z)‖ ^ 2) ≤ _
  simp_rw [smoothed_shift_eq]
  have h := TwoGrad.matrix_complex_sq_le (smoothing ((k + 1) * N))
    (fun z => v (z + m • unitSite l) - v z) smoothing_norm_le
  rw [one_pow, one_mul] at h
  exact h.trans (indicatorLift_shift_sq hN hr m hm l u)

private theorem smoothed_block_transpose {s N : ℕ} [NeZero s] [NeZero N]
    (u : TorusSite N → ℂ) (x : TorusSite (s * N)) :
    (∑ y, (((s : ℝ) • (blockAvg s N * smoothing (s * N))) y x : ℂ) * u y) =
      ∑ z, (smoothing (s * N) x z : ℂ) * indicatorLift u z := by
  have hS : (smoothing (s * N))ᵀ = smoothing (s * N) :=
    isHermitian_iff_isSymm.mp (referenceMatricesPosDef (s * N)).1.isHermitian
  have hsym (x z : TorusSite (s * N)) : smoothing (s * N) z x = smoothing (s * N) x z :=
    congr_fun (congr_fun hS x) z
  simp only [indicatorLift, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by rw [hsym]; ring

private theorem cast_smoothed_block_shift {s N L : ℕ} [NeZero s] [NeZero N] [NeZero L]
    (hL : L = s * N) (hs : Odd s) (hN : 1 < N)
    (m : ℕ) (hm : m ≤ s) (l : Fin 4) (u : TorusSite N → ℂ) :
    let B := (s : ℝ) • ((blockAvg s N).submatrix id (castSite hL) * smoothing L)
    let V (x : TorusSite L) := ∑ y, (B y x : ℂ) * u y
    (∑ x, ‖V (x + m • unitSite l) - V x‖ ^ 2) ≤ (32 * (m : ℝ) / s) * ∑ y, ‖u y‖ ^ 2 := by
  subst L
  cases s with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    obtain ⟨r, hr⟩ := hs
    intro B V
    have hV (x : TorusSite ((k + 1) * N)) :
        V x = ∑ z, (smoothing ((k + 1) * N) x z : ℂ) * indicatorLift u z := by
      exact smoothed_block_transpose u x
    simp only [hV]
    exact smoothedIndicatorLift_shift_sq hN (show k = 2 * r by omega) m hm l u

/-- Step 3 for the actual spin-to-level block matrix. The bound is
for any coarse vector and an axial shift no wider than one block. -/
public theorem spinBlockSum_shift_sq (Ch : ObservationChain) (hOdd : Odd Ch.b)
    (j : ℕ) (hj : j ≤ Ch.M) (hN : 1 < Ch.side j)
    (m : ℕ) (hm : m ≤ Ch.b ^ j) (l : Fin 4) (u : TorusSite (Ch.side j) → ℂ) :
    let V (x : TorusSite (Ch.side 0)) := ∑ y, (Ch.spinBlockSum j hj y x : ℂ) * u y
    (∑ x, ‖V (x + m • unitSite l) - V x‖ ^ 2) ≤
      (32 * (m : ℝ) / (Ch.b : ℝ) ^ j) * ∑ y, ‖u y‖ ^ 2 := by
  have hB := TwoGrad.spin_blockSum_eq Ch hOdd j hj
  change Ch.spinBlockSum j hj = _ at hB
  simp only [hB, ← Nat.cast_pow]
  exact cast_smoothed_block_shift (TwoGrad.spinSide_eq Ch j hj) hOdd.pow hN m hm l u

/-- The row norm needed to apply Gaussian domination to the difference
of a shifted row is at most one. -/
public theorem spinBlockSum_row_sq_le_one (Ch : ObservationChain) (hOdd : Odd Ch.b)
    (j : ℕ) (hj : j ≤ Ch.M) (hN : 1 < Ch.side j) (y : TorusSite (Ch.side j)) :
    ∑ x, (Ch.spinBlockSum j hj y x) ^ 2 ≤ 1 := by
  let B := Ch.spinBlockSum j hj
  have hh : 0 ≤ (1 : Matrix (TorusSite (Ch.side j)) (TorusSite (Ch.side j)) ℝ) - B * Bᵀ :=
    sub_nonneg.mpr (TwoGrad.spinBlockSum_gram_le Ch hOdd j hj hN)
  have h := hh.posSemidef.diag_nonneg (i := y)
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at h
  exact sub_nonneg.mp h

end Phi44.Proofs.Source
