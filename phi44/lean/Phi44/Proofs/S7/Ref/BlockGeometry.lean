module

public import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Distance estimates used when averaging Green functions over blocks

Paper lines 704–706. Scaling multiplies distances between the block centers,
and the sum of the inverse squared distance in a ball of radius `R` is of
order `(R + 1)²`.
-/

open Finset

namespace Phi44.Proofs

private theorem scale_sub_val {s N : ℕ} [NeZero s] [NeZero N] (a b : ZMod N) :
    ((((a.val * s : ℕ) : ZMod (s * N)) - ((b.val * s : ℕ) : ZMod (s * N))).val) =
      (a - b).val * s := by
  have he : (((a - b).val : ℤ) : ZMod N) =
      (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod N) := by
    simp only [Int.cast_natCast, Int.cast_sub, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp he
  have hh : (((a - b).val * s : ℕ) : ZMod (s * N)) =
      ((a.val * s : ℕ) : ZMod (s * N)) - ((b.val * s : ℕ) : ZMod (s * N)) := by
    have hd : ((s * N : ℕ) : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) * s - (a - b).val * s := by
      refine ⟨k, ?_⟩
      rw [← sub_mul, hk, Nat.cast_mul]
      ring
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (((a - b).val : ℤ) * s) (((a.val : ℤ) - (b.val : ℤ)) * s) (s * N)).mpr hd
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Nat.cast_mul, sub_mul] using h
  rw [← hh, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [Nat.mul_comm s N]
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (a - b)) (NeZero.pos s)

/-- Exact scaling of the graph distance between block centers. -/
public theorem torusDist1_scaleSite {s N : ℕ} [NeZero s] [NeZero N] (x y : TorusSite N) :
    torusDist1 (scaleSite s x) (scaleSite s y) = s * torusDist1 x y := by
  simp only [torusDist1, cdist, scaleSite, scale_sub_val, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  let a := (x j - y j).val
  let b := (y j - x j).val
  change min (a * s) (b * s) = s * min a b
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right s h), Nat.mul_comm]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right s h), Nat.mul_comm]

private noncomputable def axisWeight (k : ℤ) : ℝ := (Real.sqrt (1 + |(k : ℝ)|))⁻¹

private theorem axisWeight_nonneg (k : ℤ) : 0 ≤ axisWeight k :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem axisWeight_sum (R : ℕ) :
    ∑ k ∈ Finset.Icc (-(R : ℤ)) R, axisWeight k ≤ 4 * Real.sqrt ((R : ℝ) + 1) := by
  classical
  let A := (range (R + 1)).image (fun n : ℕ => (n : ℤ))
  let B := (range (R + 1)).image (fun n : ℕ => -(n : ℤ))
  have hsub : Finset.Icc (-(R : ℤ)) R ⊆ A ∪ B := by
    intro k hk
    have h := Finset.mem_Icc.mp hk
    cases k with
    | ofNat n =>
      apply mem_union_left
      have hn : (n : ℤ) ≤ R := h.2
      exact mem_image.mpr ⟨n, mem_range.mpr (by omega), rfl⟩
    | negSucc n =>
      apply mem_union_right
      exact mem_image.mpr ⟨n + 1, mem_range.mpr (by omega), Int.neg_ofNat_succ _ |>.symm⟩
  have hstep (n : ℕ) : axisWeight (n : ℤ) ≤
      2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
    have hp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hq : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hsq : (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) *
        (Real.sqrt ((n : ℝ) + 1) + Real.sqrt n) = 1 := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_sub_cancel_left]
    have hnon := sub_nonneg.mpr hq
    unfold axisWeight
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), add_comm 1]
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left (show Real.sqrt ((n : ℝ) + 1) + Real.sqrt n ≤
      2 * Real.sqrt ((n : ℝ) + 1) by linarith only [hq]) hnon
    nlinarith only [hh, hsq]
  have hsum : ∑ n ∈ range (R + 1), axisWeight (n : ℤ) ≤ 2 * Real.sqrt ((R : ℝ) + 1) := by
    have hh := sum_le_sum (s := range (R + 1)) fun n _ => hstep n
    rw [← mul_sum] at hh
    have ht := sum_range_sub (fun n : ℕ => Real.sqrt n) (R + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, sub_zero] at ht
    rw [ht] at hh
    exact hh
  have ha : ∑ k ∈ A, axisWeight k ≤ 2 * Real.sqrt ((R : ℝ) + 1) := by
    dsimp only [A]
    rw [sum_image (f := axisWeight) (g := fun n : ℕ => (n : ℤ))
      (fun a _ b _ (h : (a : ℤ) = b) => by exact_mod_cast h)]
    exact hsum
  have hb : ∑ k ∈ B, axisWeight k ≤ 2 * Real.sqrt ((R : ℝ) + 1) := by
    dsimp only [B]
    rw [sum_image (f := axisWeight) (g := fun n : ℕ => -(n : ℤ))
      (fun a _ b _ (h : -(a : ℤ) = -b) => by exact_mod_cast neg_inj.mp h)]
    simpa only [axisWeight, Int.cast_neg, abs_neg] using hsum
  calc
    _ ≤ ∑ k ∈ A ∪ B, axisWeight k :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => axisWeight_nonneg k
    _ ≤ (∑ k ∈ A, axisWeight k) + ∑ k ∈ B, axisWeight k :=
      by
        have h : (∑ k ∈ A ∪ B, axisWeight k) + ∑ k ∈ A ∩ B, axisWeight k =
            (∑ k ∈ A, axisWeight k) + ∑ k ∈ B, axisWeight k := sum_union_inter
        have hh : 0 ≤ ∑ k ∈ A ∩ B, axisWeight k := sum_nonneg fun _ _ => axisWeight_nonneg _
        linarith only [h, hh]
    _ ≤ _ := by linarith only [ha, hb]

/-- A uniform finite-volume estimate on sums of the inverse squared graph
distance over a graph ball, including balls that wrap around the torus. -/
public theorem torusDist1_ball_inv_sq_sum {N : ℕ} [NeZero N] (R : ℕ) (x : TorusSite N) :
    ∑ y ∈ univ.filter (fun y => torusDist1 x y ≤ R), (1 + (torusDist1 x y : ℝ))⁻¹ ^ 2 ≤
      256 * ((R : ℝ) + 1) ^ 2 := by
  classical
  let e (y : TorusSite N) : Site := fun k => (x k - y k).valMinAbs
  have he : Function.Injective e := by
    intro y z h
    funext k
    exact sub_right_inj.mp (ZMod.injective_valMinAbs (congrFun h k))
  have hsub : (univ.filter fun y => torusDist1 x y ≤ R).image e ⊆ box R := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    apply Fintype.mem_piFinset.mpr
    intro k
    have hh : cdist (x k) (y k) ≤ torusDist1 x y :=
      single_le_sum (f := fun i => cdist (x i) (y i)) (fun _ _ => Nat.zero_le _) (mem_univ k)
    rw [cdist_eq_valMinAbs] at hh
    have h := hh.trans (mem_filter.mp hy).2
    exact mem_Icc.mpr ⟨by dsimp only [e]; omega, by dsimp only [e]; omega⟩
  have hpoint (y : TorusSite N) :
      (1 + (torusDist1 x y : ℝ))⁻¹ ^ 2 ≤ ∏ k, axisWeight (e y k) := by
    rw [torusDist1_eq_l1_minLift]
    let d := l1Site (e y)
    have hd := l1Site_nonneg (e y)
    have hroot : 0 < Real.sqrt (1 + d) := Real.sqrt_pos.mpr (by positivity)
    have hh (k : Fin 4) : axisWeight (e y k) ≥ (Real.sqrt (1 + d))⁻¹ := by
      unfold axisWeight
      apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      apply Real.sqrt_le_sqrt
      exact add_le_add le_rfl (single_le_sum (fun i _ => abs_nonneg ((e y i : ℤ) : ℝ)) (mem_univ k))
    change (1 + d)⁻¹ ^ 2 ≤ _
    calc
      _ = ∏ _ : Fin 4, (Real.sqrt (1 + d))⁻¹ := by
        simp only [prod_const, card_univ, Fintype.card_fin, inv_pow]
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => inv_nonneg.mpr hroot.le) (fun k _ => hh k)
  calc
    _ ≤ ∑ y ∈ univ.filter (fun y => torusDist1 x y ≤ R), ∏ k, axisWeight (e y k) :=
      sum_le_sum fun y _ => hpoint y
    _ = ∑ z ∈ (univ.filter (fun y => torusDist1 x y ≤ R)).image e, ∏ k, axisWeight (z k) :=
      (sum_image (f := fun z : Site => ∏ k, axisWeight (z k))
        (fun _ _ _ _ h => he h)).symm
    _ ≤ ∑ z ∈ box R, ∏ k, axisWeight (z k) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg fun _ _ => axisWeight_nonneg _)
    _ = (∑ k ∈ Icc (-(R : ℤ)) R, axisWeight k) ^ 4 := by
      rw [box, sum_prod_piFinset]
      simp
    _ ≤ (4 * Real.sqrt ((R : ℝ) + 1)) ^ 4 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => axisWeight_nonneg _) (axisWeight_sum R) 4
    _ = _ := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul,
        Real.sq_sqrt (by positivity)]
      norm_num

end Phi44.Proofs
