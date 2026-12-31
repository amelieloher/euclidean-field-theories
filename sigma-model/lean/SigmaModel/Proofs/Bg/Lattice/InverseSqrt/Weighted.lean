module

public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Scalar
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Spectral
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # InverseSqrtWeighted
Uniform decay in the distance weights of L3975–L3979, by interpolating the
spectral and weighted entry bounds on each power.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SigmaModel.Bg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def weightedEntry (d : ι → ι → ℝ) (a : ℝ)
    (A : Matrix ι ι ℝ) (i j : ι) : ℝ := Real.exp (a * d i j) * ‖A i j‖

omit [Fintype ι] [DecidableEq ι] in
private theorem weightedEntry_nonneg (d : ι → ι → ℝ) (a : ℝ)
    (A : Matrix ι ι ℝ) (i j : ι) : 0 ≤ weightedEntry d a A i j := by
  unfold weightedEntry
  positivity

omit [DecidableEq ι] in
private theorem weightedRow_mul (d : ι → ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (htri : ∀ i j k, d i k ≤ d i j + d j k) (A H : Matrix ι ι ℝ)
    {U V : ℝ} (hU : ∀ i, ∑ j, weightedEntry d a A i j ≤ U)
    (hV : ∀ i, ∑ j, weightedEntry d a H i j ≤ V) (hV0 : 0 ≤ V) (i : ι) :
    ∑ j, weightedEntry d a (A * H) i j ≤ U * V := by
  calc
    _ ≤ ∑ j, ∑ k, weightedEntry d a A i k * weightedEntry d a H k j := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold weightedEntry
      rw [Matrix.mul_apply]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htri i k j) ha)
      rw [mul_add, Real.exp_add] at h
      simpa only [mul_mul_mul_comm] using
        mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ∑ k, weightedEntry d a A i k * ∑ j, weightedEntry d a H k j := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hV k)
        (weightedEntry_nonneg d a A i k)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hU i) hV0

private theorem weightedRow_one (d : ι → ι → ℝ) (a : ℝ) (hdiag : ∀ i, d i i = 0)
    (i : ι) : (∑ j, weightedEntry d a 1 i j) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp [weightedEntry, hdiag]
  · intro j _ hj
    rw [weightedEntry, Matrix.one_apply_ne hj.symm, norm_zero, mul_zero]
  · simp

private theorem weightedRow_shift (d : ι → ι → ℝ) {a B C : ℝ} (hC : 0 < C)
    (hdiag : ∀ i, d i i = 0) (H : Matrix ι ι ℝ) (hH : KernelBound d a H B B) (i : ι) :
    ∑ j, weightedEntry d a ((1 : Matrix ι ι ℝ) - C⁻¹ • H) i j ≤ 1 + B / C := by
  have hrow := (hH.1 i).2
  rw [tsum_fintype] at hrow
  calc
    _ ≤ ∑ j, (weightedEntry d a 1 i j + C⁻¹ * weightedEntry d a H i j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [weightedEntry, Matrix.sub_apply, Matrix.smul_apply]
      calc
        _ ≤ Real.exp (a * d i j) *
            (‖(1 : Matrix ι ι ℝ) i j‖ + ‖C⁻¹ • H i j‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
        _ = _ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
          ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, weightedRow_one d a hdiag i,
        div_eq_inv_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hrow (inv_nonneg.mpr hC.le)) _

private theorem entry_norm_le (M : Matrix ι ι ℝ) (i j : ι) : ‖M i j‖ ≤ ‖M‖ := by
  let x : EuclideanSpace ℝ ι := PiLp.single 2 j 1
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hcol : M *ᵥ x = M.col j := by
    rw [show x.ofLp = Pi.single j 1 from PiLp.ofLp_single 2 j 1, Matrix.mulVec_single_one]
  have h := M.l2_opNorm_mulVec x
  rw [hx, mul_one, hcol] at h
  exact (PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℝ).symm (M.col j)) i).trans h

private theorem interpolate_entry {q s M a D X : ℝ} (hs : 0 < s)
    (hq : q = s ^ 2) (hM : 0 ≤ M) (ha : 0 < a) (hX : 0 ≤ X)
    {n : ℕ} (hn : M * s ^ n ≤ 1) (k : ℕ)
    (hplain : X ≤ q ^ k) (hweight : Real.exp (a * D) * X ≤ M ^ k) :
    X ≤ s ^ k * Real.exp (-(a / (n + 2 : ℕ)) * D) := by
  have hrate : M * q ^ (n + 1) ≤ s ^ (n + 2) := by
    rw [hq, ← pow_mul, show 2 * (n + 1) = n + (n + 2) by omega, pow_add, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg hs.le _) hn
  have hdiv : X ≤ M ^ k * Real.exp (-(a * D)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hweight
  apply (pow_le_pow_iff_left₀ hX (by positivity) (by omega : n + 2 ≠ 0)).mp
  rw [pow_succ, mul_pow, ← pow_mul s k, ← Real.exp_nat_mul]
  have he : ((n + 2 : ℕ) : ℝ) * (-(a / (n + 2 : ℕ)) * D) = -(a * D) := by
    have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [he]
  calc
    _ ≤ (q ^ k) ^ (n + 1) * (M ^ k * Real.exp (-(a * D))) :=
      mul_le_mul (pow_le_pow_left₀ hX hplain _) hdiv hX (by rw [hq]; positivity)
    _ = (M * q ^ (n + 1)) ^ k * Real.exp (-(a * D)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k]
      ring
    _ ≤ (s ^ (k * (n + 2))) * Real.exp (-(a * D)) := by
      have h := pow_le_pow_left₀ (by rw [hq]; positivity : 0 ≤ M * q ^ (n + 1)) hrate k
      rw [Nat.mul_comm k (n + 2), pow_mul]
      exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

omit [DecidableEq ι] in
private theorem distance_sum_bound {b V : ℝ} (hb : 0 < b) (hV : 0 < V)
    (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hcard : ∀ r : ℕ, (Nat.card {j : ι // d j ≤ (r : ℝ)} : ℝ) ≤ V * (1 + r) ^ 2) :
    ∑ j, Real.exp (-b * d j) ≤
      Real.exp b * V * ∑' r : ℕ, (1 + (r : ℝ)) ^ 2 * Real.exp (-b * r) := by
  classical
  let shell (j : ι) := ⌈d j⌉₊
  let I := Finset.univ.image shell
  let f (r : ℕ) := (1 + (r : ℝ)) ^ 2 * Real.exp (-b * r)
  have hfs : Summable f := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul 2 hb
    have h' := ((summable_nat_add_iff 1).2 h).mul_left (Real.exp b)
    refine h'.congr fun r => ?_
    dsimp only [f]
    rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_comm (Real.exp b), mul_assoc,
      ← Real.exp_add]
    rw [show b + -b * ((r : ℝ) + 1) = -b * (r : ℝ) by ring, add_comm (r : ℝ) 1]
  have hmaps : ∀ j ∈ (Finset.univ : Finset ι), shell j ∈ I :=
    fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ r ∈ I, (Real.exp b * V) * f r := by
      refine Finset.sum_le_sum fun r _ => ?_
      let U := Finset.univ.filter fun j => shell j = r
      have hcard' : (U.card : ℝ) ≤ V * (1 + r) ^ 2 := by
        refine (Nat.cast_le.mpr (Finset.card_le_card (t := Finset.univ.filter
          (fun j => d j ≤ (r : ℝ))) ?_)).trans ?_
        · intro j hj
          have h := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ Nat.le_ceil (d j)⟩
        · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard r
      change ∑ j ∈ U, Real.exp (-b * d j) ≤ _
      calc
        _ ≤ ∑ _j ∈ U, Real.exp b * Real.exp (-b * r) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := Nat.ceil_lt_add_one (hd j)
          have hj' : ⌈d j⌉₊ = r := (Finset.mem_filter.mp hj).2
          rw [hj'] at hr
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hr.le)]
        _ = (U.card : ℝ) * (Real.exp b * Real.exp (-b * r)) := by simp
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_right hcard' (by positivity)).trans_eq ?_
          dsimp only [f]
          ring
    _ = (Real.exp b * V) * ∑ r ∈ I, f r := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hfs.sum_le_tsum I fun r _ => by dsimp [f]; positivity) (by positivity)

private theorem weighted_power_entry (d : ι → ι → ℝ) {a M : ℝ} (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hdiag : ∀ i, d i i = 0) (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (A : Matrix ι ι ℝ) (hA : ∀ i, ∑ j, weightedEntry d a A i j ≤ M) (k : ℕ)
    (i j : ι) : weightedEntry d a (A ^ k) i j ≤ M ^ k := by
  have hrow : ∀ n : ℕ, ∀ i, ∑ j, weightedEntry d a (A ^ n) i j ≤ M ^ n := by
    intro n
    induction n with
    | zero =>
        intro i
        rw [pow_zero, pow_zero, weightedRow_one d a hdiag i]
    | succ n ih =>
        rw [pow_succ, pow_succ]
        exact weightedRow_mul d ha htri _ _ ih hA hM
  exact (Finset.single_le_sum (fun j _ => weightedEntry_nonneg d a _ i j)
    (Finset.mem_univ j)).trans (hrow k i)

theorem InverseSqrtWeighted.proof : InverseSqrtWeighted.Stmt := by
  intro c C a B V hc hcC ha hB hV
  have hC := hc.trans_le hcC
  let q := max (1 - c / C) (1 / 2)
  have hq0 : 0 < q := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  have hq1 : q < 1 := max_lt (by linarith [div_pos hc hC]) (by norm_num)
  let s := Real.sqrt q
  have hs : 0 < s := Real.sqrt_pos.2 hq0
  have hs' : s < 1 := by simpa [s] using Real.sqrt_lt_sqrt hq0.le hq1
  let M := 1 + B / C
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hM) hs'
  have hn' : M * s ^ n ≤ 1 := by
    simpa [hM.ne'] using mul_le_mul_of_nonneg_left hn.le hM.le
  let b := a / (n + 2 : ℕ) / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b < a := by
    have hden : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    dsimp only [b]
    have hd := div_le_self ha.le hden
    linarith only [hd, ha]
  let P := (Real.sqrt C)⁻¹ * (1 - s)⁻¹
  let W := Real.exp b * V * ∑' r : ℕ, (1 + (r : ℝ)) ^ 2 * Real.exp (-b * r)
  refine ⟨b, P * W + 1, hb, hb', ?_, ?_⟩
  · have hW : 0 ≤ W := by
      dsimp only [W]
      exact mul_nonneg (by positivity) (tsum_nonneg fun r => by positivity)
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    linarith only [mul_nonneg hP hW]
  · intro ι _ _ d H hd hdiag htri hcard hH hkernel N
    let A : Matrix ι ι ℝ := 1 - C⁻¹ • H
    have hAn : ‖A‖ ≤ q :=
      (InverseSqrtEstimates.norm_shifted_le hc hcC hH).trans (le_max_left _ _)
    have hAr (i : ι) : ∑ j, weightedEntry d a A i j ≤ M :=
      weightedRow_shift d hC hdiag H hkernel i
    have hp (k : ℕ) (i j : ι) :
        ‖(A ^ k) i j‖ ≤ s ^ k * Real.exp (-(a / (n + 2 : ℕ)) * d i j) := by
      refine interpolate_entry hs (Real.sq_sqrt hq0.le).symm hM.le ha (norm_nonneg _)
        hn' k ?_ (weighted_power_entry d ha.le hM.le hdiag htri A hAr k i j)
      cases k with
      | zero =>
          simp only [pow_zero, Matrix.one_apply]
          split <;> simp
      | succ k =>
          exact (entry_norm_le _ i j).trans ((norm_pow_le' _ (Nat.zero_lt_succ k)).trans
            (pow_le_pow_left₀ (norm_nonneg _) hAn _))
    have hpoly (i j : ι) :
        ‖invSqrtMatrix C N H i j‖ ≤ P * Real.exp (-(a / (n + 2 : ℕ)) * d i j) := by
      rw [invSqrtMatrix, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      simp only [Matrix.smul_apply, norm_smul]
      have hconst : 0 ≤ (Real.sqrt C)⁻¹ := by positivity
      calc
        _ ≤ ∑ k ∈ Finset.range (N + 1),
            (Real.sqrt C)⁻¹ * (s ^ k * Real.exp (-(a / (n + 2 : ℕ)) * d i j)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hc := InverseSqrtPolynomial.proof.1 k
          rw [Real.norm_of_nonneg (mul_nonneg hconst hc.1.le)]
          refine mul_le_mul ?_ (hp k i j) (norm_nonneg _) hconst
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hc.2 hconst
        _ ≤ _ := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((hasSum_geometric_of_lt_one hs.le hs').summable.sum_le_tsum _
              (fun k _ => pow_nonneg hs.le k) |>.trans_eq
                (hasSum_geometric_of_lt_one hs.le hs').tsum_eq) hconst) (Real.exp_pos _).le
    have hw (i j : ι) :
        Real.exp (b * d i j) * ‖invSqrtMatrix C N H i j‖ ≤ P * Real.exp (-b * d i j) := by
      apply (mul_le_mul_of_nonneg_left (hpoly i j) (Real.exp_pos _).le).trans_eq
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [b]
      ring
    have hrow (i : ι) : ∑ j, Real.exp (-b * d i j) ≤ W :=
      distance_sum_bound hb hV (d i) (fun j => (hd i j).1) (hcard i)
    have hP : 0 ≤ P := by dsimp [P]; positivity
    constructor
    · intro i
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype]
      calc
        _ ≤ ∑ j, P * Real.exp (-b * d i j) := Finset.sum_le_sum fun j _ => hw i j
        _ ≤ P * W := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow i) hP
        _ ≤ _ := le_add_of_nonneg_right zero_le_one
    · intro j
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype]
      calc
        _ ≤ ∑ i, P * Real.exp (-b * d j i) := Finset.sum_le_sum fun i _ => by
          rw [← (hd i j).2]
          exact hw i j
        _ ≤ P * W := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow j) hP
        _ ≤ _ := le_add_of_nonneg_right zero_le_one

end SigmaModel.Bg
