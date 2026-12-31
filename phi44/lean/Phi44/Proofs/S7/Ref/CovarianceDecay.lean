module

public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.Ref.FineCovariance
import Phi44.Proofs.S7.Ref.RealSymbol

/-!
# Covariance decay after averaging over blocks

Paper equation `e.refcov` and lines 704–708. The fine covariance bound is
summed over the two blocks, using the ball sum for nearby block centers.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem ref_block_sum_decay (hp : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (A : Matrix (TorusSite (s * N)) (TorusSite (s * N)) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ u v, 0 ≤ A u v ∧ A u v ≤ M / (1 + (torusDist1 u v : ℝ)) ^ 2)
    (x y : TorusSite N) :
    let T := blockAvg s N
    0 ≤ (T * A * Tᵀ) x y ∧
      (T * A * Tᵀ) x y ≤ (3504384 * M) / (1 + (torusDist1 x y : ℝ)) ^ 2 := by
  classical
  intro T
  let X := Finset.univ.filter (inBlock s x)
  let Y := Finset.univ.filter (inBlock s y)
  let d := (torusDist1 x y : ℝ)
  let S := (∑ u ∈ X, ∑ v ∈ Y, A u v)
  let r := ((s : ℝ) ^ 3)⁻¹
  have hex (v : TorusSite (s * N)) : (T * A) x v = r * ∑ u ∈ X, A u v := by
    simp only [T, Matrix.mul_apply, blockAvg, Matrix.of_apply, ite_mul, zero_mul,
      ← Finset.sum_filter, ← Finset.mul_sum, r, X]
  have he : (T * A * Tᵀ) x y = r ^ 2 * S := by
    calc
      _ = ∑ v, (r * ∑ u ∈ X, A u v) * T y v := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hex]
      _ = ∑ v ∈ Y, r ^ 2 * ∑ u ∈ X, A u v := by
        simp only [T, blockAvg, Matrix.of_apply, r, mul_ite, mul_zero, ← Finset.sum_filter, Y]
        exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by
        dsimp only [S]
        rw [← Finset.mul_sum, Finset.sum_comm]
  have hs0 : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hxcard : X.card = s ^ 4 := blockAvg_block_card hp s N hs x
  have hycard : Y.card = s ^ 4 := blockAvg_block_card hp s N hs y
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (hA u v).1
  have hcenter : (torusDist1 (scaleSite s x) (scaleSite s y) : ℝ) = s * d := by
    rw [torusDist1_scaleSite, Nat.cast_mul]
  have hleft (u : TorusSite (s * N)) (hu : u ∈ X) :
      (torusDist1 u (scaleSite s x) : ℝ) < 2 * s :=
    inBlock_dist1_lt x u (Finset.mem_filter.mp hu).2
  have hright (v : TorusSite (s * N)) (hv : v ∈ Y) :
      (torusDist1 v (scaleSite s y) : ℝ) < 2 * s :=
    inBlock_dist1_lt y v (Finset.mem_filter.mp hv).2
  rw [he]
  refine ⟨mul_nonneg (sq_nonneg _) hS0, ?_⟩
  change ((s : ℝ) ^ 3)⁻¹ ^ 2 * S ≤ 3504384 * M / (1 + d) ^ 2
  by_cases hnear : d < 8
  · have hrow (u : TorusSite (s * N)) (hu : u ∈ X) :
        (∑ v ∈ Y, A u v) ≤ M * (256 * ((12 * s : ℝ) + 1) ^ 2) := by
      have hY : Y ⊆ Finset.univ.filter (fun v => torusDist1 u v ≤ 12 * s) := by
        intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : (torusDist1 u v : ℝ) ≤ torusDist1 u (scaleSite s x) + torusDist1 (scaleSite s x) v := by
          exact_mod_cast torusDist1_triangle u (scaleSite s x) v
        have h2 : (torusDist1 (scaleSite s x) v : ℝ) ≤
            torusDist1 (scaleSite s x) (scaleSite s y) + torusDist1 (scaleSite s y) v := by
          exact_mod_cast torusDist1_triangle (scaleSite s x) (scaleSite s y) v
        rw [torusDist1_symm (scaleSite s y) v, hcenter] at h2
        have hh : (torusDist1 u v : ℝ) ≤ 12 * s := by
          nlinarith only [h1, h2, hleft u hu, hright v hv, mul_le_mul_of_nonneg_left hnear.le hs0.le]
        exact_mod_cast hh
      calc
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v => torusDist1 u v ≤ 12 * s), A u v :=
          Finset.sum_le_sum_of_subset_of_nonneg hY (fun v _ _ => (hA u v).1)
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v => torusDist1 u v ≤ 12 * s),
            M * (1 + (torusDist1 u v : ℝ))⁻¹ ^ 2 := Finset.sum_le_sum fun v _ => by
          simpa only [inv_pow, ← div_eq_mul_inv] using (hA u v).2
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          have hsumb := torusDist1_ball_inv_sq_sum (12 * s) u
          rw [Nat.cast_mul, Nat.cast_ofNat] at hsumb
          exact mul_le_mul_of_nonneg_left hsumb hM
    have hS : S ≤ (s : ℝ) ^ 4 * (M * (256 * ((12 * s : ℝ) + 1) ^ 2)) := by
      calc
        _ ≤ ∑ _ ∈ X, M * (256 * ((12 * s : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum hrow
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hxcard, Nat.cast_pow]
    have hsc : (12 * s + 1 : ℝ) ^ 2 ≤ (13 * s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hs1]) 2
    have hnear' : (1 + d) ^ 2 ≤ 81 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + d)
        (show 1 + d ≤ 9 by linarith only [hnear]) 2
      norm_num at hh
      exact hh
    calc
      _ ≤ ((s : ℝ) ^ 3)⁻¹ ^ 2 * ((s : ℝ) ^ 4 * (M * (256 * ((12 * s : ℝ) + 1) ^ 2))) :=
        mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      _ ≤ ((s : ℝ) ^ 3)⁻¹ ^ 2 * ((s : ℝ) ^ 4 * (M * (256 * (13 * s : ℝ) ^ 2))) := by gcongr
      _ = 43264 * M := by field_simp [hs0.ne']; ring
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < (1 + d) ^ 2)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left hnear' hM])
  · have hd8 : 8 ≤ d := le_of_not_gt hnear
    have hfar (u : TorusSite (s * N)) (hu : u ∈ X) (v : TorusSite (s * N)) (hv : v ∈ Y) :
        (s : ℝ) * (1 + d) / 3 ≤ 1 + (torusDist1 u v : ℝ) := by
      have h1 : (torusDist1 (scaleSite s x) (scaleSite s y) : ℝ) ≤
          torusDist1 (scaleSite s x) u + torusDist1 u (scaleSite s y) := by
        exact_mod_cast torusDist1_triangle (scaleSite s x) u (scaleSite s y)
      have h2 : (torusDist1 u (scaleSite s y) : ℝ) ≤
          torusDist1 u v + torusDist1 v (scaleSite s y) := by
        exact_mod_cast torusDist1_triangle u v (scaleSite s y)
      rw [hcenter, torusDist1_symm (scaleSite s x) u] at h1
      nlinarith only [h1, h2, hleft u hu, hright v hv, mul_le_mul_of_nonneg_left hd8 hs0.le]
    have hentry (u : TorusSite (s * N)) (hu : u ∈ X) (v : TorusSite (s * N)) (hv : v ∈ Y) :
        A u v ≤ M / (((s : ℝ) * (1 + d) / 3) ^ 2) :=
      (hA u v).2.trans (div_le_div_of_nonneg_left hM (by positivity)
        (pow_le_pow_left₀ (by positivity) (hfar u hu v hv) 2))
    have hS : S ≤ (s : ℝ) ^ 8 * (M / (((s : ℝ) * (1 + d) / 3) ^ 2)) := by
      calc
        _ ≤ ∑ _ ∈ X, ∑ _ ∈ Y, M / (((s : ℝ) * (1 + d) / 3) ^ 2) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hentry u hu v hv
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hxcard, hycard, Nat.cast_pow]; ring
    calc
      _ ≤ ((s : ℝ) ^ 3)⁻¹ ^ 2 * ((s : ℝ) ^ 8 * (M / (((s : ℝ) * (1 + d) / 3) ^ 2))) :=
        mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      _ = (9 * M) / (1 + d) ^ 2 := by
        field_simp [hs0.ne', show (1 : ℝ) + d ≠ 0 by positivity]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hM]) (sq_nonneg _)

/-- Proposition 7.1, equation `e.refcov`. -/
public theorem refCov_decay (hp : GaussianReference.planeWave.Stmt)
    (hwalk : RandomWalkKernel.gaussianBound.Stmt) (htorus : RandomWalkKernel.torus.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b →
      ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
        ∀ x y : TorusSite N, |refCov b m N ν t x y| ≤ C / (1 + torusDist x y) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := refFineCovariance_decay hwalk htorus
  refine ⟨3504384 * C + 2, by positivity, ?_⟩
  intro b N _ _ hb hodd m ν hν t ht hm x y
  have h := ref_block_sum_decay hp (hodd.pow (n := m)) (refEnergy b m N ν t)⁻¹ hC.le
    (hbound b m N ν hν t ht hm) x y
  have hτ := tau_mem_Icc hb m
  unfold refCov
  rw [Matrix.add_apply, abs_of_nonneg (add_nonneg h.1 (by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hτ.1 (by rw [Matrix.one_apply]; split_ifs <;> norm_num)))]
  have he : (tau b m • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) x y ≤
      2 / (1 + (torusDist1 x y : ℝ)) ^ 2 := by
    classical
    by_cases hxy : x = y
    · subst y
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
        torusDist1, cdist, sub_self, ZMod.val_zero, min_self, Finset.sum_const_zero, Nat.cast_zero,
        add_zero, one_pow, div_one] using hτ.2
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hxy, smul_zero]
      positivity
  calc
    _ ≤ (3504384 * C) / (1 + (torusDist1 x y : ℝ)) ^ 2 + 2 / (1 + (torusDist1 x y : ℝ)) ^ 2 :=
      add_le_add h.2 he
    _ ≤ _ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_left (by positivity)
        (by positivity [Real.sqrt_nonneg (∑ k, (cdist (x k) (y k) : ℝ) ^ 2)])
        (pow_le_pow_left₀ (by positivity [Real.sqrt_nonneg (∑ k, (cdist (x k) (y k) : ℝ) ^ 2)])
          (add_le_add le_rfl (torusDist_le_dist1 x y)) 2)

end Phi44.Proofs
