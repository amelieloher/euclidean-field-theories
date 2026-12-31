module

public import SigmaModel.Proofs.Pred.MassiveGreen.RadialSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dyadic shell norms
P2:L2423–2427. Counting norms of the polynomial shell bounds.
-/

public section

namespace SigmaModel.MassiveGreen

@[expose] noncomputable def radius (k : ℕ) : ℝ := ((2:ℝ)^k)⁻¹

@[expose] noncomputable def shell (j k : ℕ) (x : Lattice) : ℝ :=
  radius k ^ j * (1 + radius k * stepNorm x)⁻¹ ^ 4

@[expose] noncomputable def shellSum (j N : ℕ) (x : Lattice) : ℝ :=
  ∑ k ∈ Finset.range N, shell j k x

theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

theorem radius_le_one (k : ℕ) : radius k ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2))

theorem shell_nonneg (j k : ℕ) (x : Lattice) : 0 ≤ shell j k x := by
  unfold shell
  have := radius_pos k
  positivity

theorem shell_le (j k : ℕ) (x : Lattice) : shell j k x ≤ radius k ^ j := by
  unfold shell
  have hr := radius_pos k
  have h : (1+radius k*stepNorm x)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (stepNorm x))])
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h)

theorem shell_summable (j k : ℕ) : Summable (shell j k) :=
  ((lattice_inv_four_mass (radius_pos k) (radius_le_one k)).1).mul_left _

theorem shell_mass (j k : ℕ) :
    (∑' x, shell j k x) ≤ radius k ^ j * (16 / radius k ^ 2) := by
  unfold shell
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (lattice_inv_four_mass (radius_pos k) (radius_le_one k)).2
    (pow_nonneg (radius_pos k).le _)

theorem shellSum_summable (j N : ℕ) : Summable (shellSum j N) :=
  summable_sum (fun k _ => shell_summable j k)

theorem shellSum_mass_one (N : ℕ) :
    (∑' x, shellSum 1 N x) ≤ 16 * (2:ℝ)^N := by
  unfold shellSum
  rw [Summable.tsum_finsetSum fun k _ => shell_summable 1 k]
  calc
    _ ≤ ∑ k ∈ Finset.range N, 16 * (2:ℝ)^k := by
      apply Finset.sum_le_sum
      intro k hk
      have hr := radius_pos k
      refine (shell_mass 1 k).trans ?_
      unfold radius
      field_simp
      exact le_rfl
    _ = 16 * ∑ k ∈ Finset.range N, (2:ℝ)^k := by rw [Finset.mul_sum]
    _ ≤ _ := by
      gcongr
      have h := geom_sum_mul (2:ℝ) N
      norm_num at h
      linarith

theorem shellSum_mass_two (N : ℕ) :
    (∑' x, shellSum 2 N x) ≤ 16 * N := by
  unfold shellSum
  rw [Summable.tsum_finsetSum fun k _ => shell_summable 2 k]
  calc
    _ ≤ ∑ k ∈ Finset.range N, (16:ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      refine (shell_mass 2 k).trans ?_
      have hr := radius_pos k
      field_simp
      exact le_rfl
    _ = _ := by simp [mul_comm]

private theorem cross_summable (j k l : ℕ) :
    Summable (fun x => shell j k x * shell j l x) := by
  apply ((shell_summable j k).mul_right (radius l ^ j)).of_nonneg_of_le
  · intro x
    exact mul_nonneg (shell_nonneg _ _ _) (shell_nonneg _ _ _)
  · intro x
    exact mul_le_mul_of_nonneg_left (shell_le j l x) (shell_nonneg _ _ _)

private theorem cross_mass (j k l : ℕ) :
    (∑' x, shell j k x * shell j l x) ≤
      radius k ^ j * radius l ^ j * (16 / radius k ^ 2) := by
  calc
    _ ≤ ∑' x, shell j k x * radius l ^ j :=
      (cross_summable j k l).tsum_le_tsum
        (fun x => mul_le_mul_of_nonneg_left (shell_le j l x) (shell_nonneg _ _ _))
        ((shell_summable j k).mul_right _)
    _ = (∑' x, shell j k x) * radius l ^ j := tsum_mul_right
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (shell_mass j k) (by
        have := radius_pos l
        positivity : 0 ≤ radius l ^ j)
      nlinarith only [h]

private theorem cross_zero (k l : ℕ) :
    (∑' x, shell 0 k x * shell 0 l x) ≤ 16 * (2:ℝ)^k * 2^l := by
  have h₁ := cross_mass 0 k l
  have h₂ := cross_mass 0 l k
  simp only [pow_zero, one_mul] at h₁ h₂
  by_cases h : k ≤ l
  · have hkl : (2:ℝ)^k ≤ 2^l := pow_le_pow_right₀ (by norm_num) h
    refine h₁.trans ?_
    unfold radius
    field_simp
    gcongr
  · have hlk : (2:ℝ)^l ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    simp_rw [mul_comm (shell 0 l _)] at h₂
    refine h₂.trans ?_
    unfold radius
    field_simp
    gcongr

private theorem cross_one (k l : ℕ) :
    (∑' x, shell 1 k x * shell 1 l x) ≤
      16 * (2:ℝ)^(min k l) / 2^(max k l) := by
  by_cases h : k ≤ l
  · refine (cross_mass 1 k l).trans ?_
    rw [min_eq_left h, max_eq_right h, pow_one, pow_one]
    unfold radius
    field_simp
    exact le_rfl
  · have h' : l ≤ k := by omega
    rw [min_eq_right h', max_eq_left h']
    have hh := cross_mass 1 l k
    simp_rw [mul_comm (shell 1 l _)] at hh
    refine hh.trans ?_
    rw [pow_one, pow_one]
    unfold radius
    field_simp
    exact le_rfl

theorem shellSum_square_summable (j N : ℕ) :
    Summable (fun x => shellSum j N x ^ 2) := by
  simp only [shellSum, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact summable_sum (fun k _ => summable_sum
    (fun l _ => cross_summable j l k))

private theorem shellSum_square_eq (j N : ℕ) :
    (∑' x, shellSum j N x ^ 2) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑' x, shell j k x * shell j l x := by
  simp only [shellSum, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Summable.tsum_finsetSum
    (fun k _ => summable_sum (fun l _ => cross_summable j l k))]
  simp_rw [Summable.tsum_finsetSum (fun l _ => cross_summable j l _)]
  exact Finset.sum_comm

theorem shellSum_square_zero (N : ℕ) :
    (∑' x, shellSum 0 N x ^ 2) ≤ 16 * ((2:ℝ)^N)^2 := by
  rw [shellSum_square_eq]
  calc
    _ ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, 16*(2:ℝ)^k*2^l :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => cross_zero k l
    _ = 16 * (∑ k ∈ Finset.range N, (2:ℝ)^k)^2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum, pow_two]
      ring
    _ ≤ _ := by
      have h := geom_sum_mul (2:ℝ) N
      norm_num at h
      gcongr
      linarith

private theorem geom_double (N : ℕ) :
    (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (2:ℝ)^(min k l)/2^(max k l)) ≤ 3*N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hrow : (∑ k ∈ Finset.range N, (2:ℝ)^k/2^N) ≤ 1 := by
      rw [← Finset.sum_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have h := geom_sum_mul (2:ℝ) N
      norm_num at h
      linarith
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ (n := N), Finset.sum_add_distrib]
    have hh (k : ℕ) (hk : k ∈ Finset.range N) : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    rw [show (∑ k ∈ Finset.range N, (2:ℝ)^min k N/2^max k N) =
        ∑ k ∈ Finset.range N, (2:ℝ)^k/2^N by
      exact Finset.sum_congr rfl (fun k hk => by rw [min_eq_left (hh k hk),
        max_eq_right (hh k hk)])]
    rw [show (∑ k ∈ Finset.range N, (2:ℝ)^min N k/2^max N k) =
        ∑ k ∈ Finset.range N, (2:ℝ)^k/2^N by
      exact Finset.sum_congr rfl (fun k hk => by rw [min_eq_right (hh k hk),
        max_eq_left (hh k hk)])]
    simp only [min_self, max_self, div_self (by positivity : (2:ℝ)^N ≠ 0), Nat.cast_succ]
    linarith

theorem shellSum_square_one (N : ℕ) :
    (∑' x, shellSum 1 N x ^ 2) ≤ 48 * N := by
  rw [shellSum_square_eq]
  calc
    _ ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      16 * (2:ℝ)^min k l/2^max k l :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => cross_one k l
    _ = 16 * ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (2:ℝ)^min k l/2^max k l := by
      simp_rw [mul_div_assoc, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith only [geom_double N]

end SigmaModel.MassiveGreen
