module

public import Phi44.Proofs.S7.Ref.MassiveGreen
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-!
# Decay of the fine reference covariance

Paper line 708. Multiplying by the smoothing matrix changes the stiffness
by `-t ℓ_m⁻² / 64`. The smoothing matrix is nonnegative, has row sum one,
and only connects neighboring sites.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem smoothing_entries {N : ℕ} [NeZero N] (x z : TorusSite N) :
    smoothing N x z = (7 / 8 : ℝ) * (if z = x then 1 else 0) +
      (64 : ℝ)⁻¹ * ∑ k, ((if z = x + unitSite k then 1 else 0) +
        (if z = x - unitSite k then 1 else 0)) := by
  classical
  by_cases h : z = x
  · subst z
    simp only [smoothing, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, laplacian, Matrix.of_apply, ite_true]
    ring
  · simp only [smoothing, Matrix.add_apply, Matrix.one_apply_ne (Ne.symm h), Matrix.smul_apply,
      smul_eq_mul, laplacian, Matrix.of_apply, h, ite_false, sub_zero, mul_zero, zero_add]

private theorem smoothing_entry_nonneg {N : ℕ} [NeZero N] (x z : TorusSite N) :
    0 ≤ smoothing N x z := by
  rw [smoothing_entries]
  exact add_nonneg (mul_nonneg (by norm_num) (by split_ifs <;> norm_num))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))

private theorem smoothing_row_sum {N : ℕ} [NeZero N] (x : TorusSite N) :
    ∑ z, smoothing N x z = 1 := by
  classical
  simp_rw [smoothing_entries]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

private theorem dist1_shift_unit_le {N : ℕ} [NeZero N] (x : TorusSite N) (k : Fin 4) :
    torusDist1 x (x + unitSite k) ≤ 1 := by
  classical
  simp only [torusDist1, cdist, Pi.add_apply, sub_add_cancel_left, add_sub_cancel_left]
  refine (Finset.sum_le_sum (g := fun j => (unitSite k j).val) fun j _ => min_le_right _ _).trans ?_
  simp only [unitSite, Pi.single_apply, apply_ite ZMod.val, ZMod.val_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ZMod.val_one_eq_one_mod]
  exact Nat.mod_le _ _

private theorem smoothing_support {N : ℕ} [NeZero N] {x z : TorusSite N}
    (h : 1 < torusDist1 x z) : smoothing N x z = 0 := by
  classical
  have hd : z ≠ x := fun hz => by subst z; simp [torusDist1, cdist, ZMod.val_zero] at h
  have hp (k : Fin 4) : z ≠ x + unitSite k := fun hz =>
    h.not_ge (hz ▸ dist1_shift_unit_le x k)
  have hm (k : Fin 4) : z ≠ x - unitSite k := by
    intro hz
    have hh := dist1_shift_unit_le z k
    rw [hz, sub_add_cancel, torusDist1_symm] at hh
    exact h.not_ge (hz.symm ▸ hh)
  simp only [smoothing_entries, hd, hp, hm, ite_false, mul_zero, add_zero, Finset.sum_const_zero]

private theorem fineCovariance_eq {b m N : ℕ} [NeZero b] [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t)
    {μ a : ℝ} (hμ : μ = t / ((b : ℝ) ^ m) ^ 2) (ha : a = ν - μ / 64) (ha0 : 0 < a) :
    (refEnergy b m N ν t)⁻¹ =
      a⁻¹ • (smoothing (b ^ m * N) *
        (-laplacian (b ^ m * N) + (μ / a) •
          (1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ))⁻¹) := by
  let L := b ^ m * N
  let B := smoothing L
  let E := refEnergy b m N ν t
  let M := -laplacian L + (μ / a) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)
  have hB := ((referenceMatricesPosDef L).1).isUnit
  have hE := ((referenceMatricesPosDef N).2 b m ν t hν ht).1.isUnit
  have he : E * B = a • M := by
    change (ν • (-laplacian L * B⁻¹) +
      (t / ((b : ℝ) ^ m) ^ 2) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) * B = _
    rw [← hμ, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det B).mp hB), Matrix.mul_one]
    simp only [M, B, smoothing, smul_add, smul_smul, ha]
    rw [show (ν - μ / 64) * (μ / (ν - μ / 64)) = μ by
      exact mul_div_cancel₀ _ (ha ▸ ha0.ne')]
    rw [sub_smul, smul_neg, smul_neg, sub_neg_eq_add,
      show μ * (64 : ℝ)⁻¹ = μ / 64 by rw [div_eq_mul_inv]]
    abel
  have hm : IsUnit M.det := by
    have h := (Matrix.isUnit_iff_isUnit_det (E * B)).mp (hE.mul hB)
    rw [he, Matrix.det_smul] at h
    exact Ne.isUnit (right_ne_zero_of_mul h.ne_zero)
  apply Matrix.inv_eq_right_inv
  change E * (a⁻¹ • (B * M⁻¹)) = 1
  rw [Matrix.mul_smul, ← Matrix.mul_assoc E B M⁻¹, he, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hm,
    smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]

/-- Fine covariance decay in the graph distance, before the block averaging
in equation `e.refcov`. -/
public theorem refFineCovariance_decay (hwalk : RandomWalkKernel.gaussianBound.Stmt)
    (htorus : RandomWalkKernel.torus.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b m N : ℕ) [NeZero b] [NeZero N],
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
        ∀ x y : TorusSite (b ^ m * N),
          0 ≤ (refEnergy b m N ν t)⁻¹ x y ∧
          (refEnergy b m N ν t)⁻¹ x y ≤ C / (1 + (torusDist1 x y : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hgreen⟩ := ref_massiveGreen_bound hwalk htorus
  refine ⟨64 * C, by positivity, ?_⟩
  intro b m N _ _ ν hν t ht hm x y
  let s := (b : ℝ) ^ m
  let L := b ^ m * N
  let μ := t / s ^ 2
  let a := ν - μ / 64
  let t' := μ / a
  let G := (-laplacian L + t' • (1 : Matrix (TorusSite L) (TorusSite L) ℝ))⁻¹
  have hs : 0 < s := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  have hs1 : 1 ≤ s := one_le_pow₀ (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne _))
  have hμ : 0 < μ := div_pos ht.1 (sq_pos_of_pos hs)
  have hμ' : μ ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hs)).mpr
    exact ht.2.trans (by nlinarith only [hs1, sq_nonneg (s - 1)])
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have ha : 1 / 4 ≤ a := by dsimp [a]; linarith only [hν.1, hμ']
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 1 / 4).trans_le ha
  have ha2 : a ≤ 2 := (sub_le_self _ (div_nonneg hμ.le (by norm_num))).trans hν.2
  have ht' : 0 < t' := div_pos hμ ha0
  have hm' : 1 / 2 ≤ t' * (L : ℝ) ^ 2 := by
    have he : t' * (L : ℝ) ^ 2 = t * (N : ℝ) ^ 2 / a := by
      simp only [t', μ, L, Nat.cast_mul, Nat.cast_pow]
      change (t / s ^ 2 / a) * (s * (N : ℝ)) ^ 2 = _
      field_simp [hs.ne', ha0.ne']
    rw [he, le_div_iff₀ ha0]
    linarith only [ha2, hm]
  have hG (z : TorusSite L) : 0 ≤ G z y ∧ G z y ≤ C / (1 + torusDist z y) ^ 2 :=
    hgreen L t' ht' hm' z y
  have hterm (z : TorusSite L) :
      smoothing L x z * G z y ≤ smoothing L x z * (16 * C / (1 + (torusDist1 x y : ℝ)) ^ 2) := by
    by_cases hz : 1 < torusDist1 x z
    · rw [smoothing_support hz, zero_mul, zero_mul]
    have hdist : (torusDist1 x y : ℝ) ≤ 1 + 2 * torusDist z y := by
      have hh : (torusDist1 x y : ℝ) ≤ torusDist1 x z + torusDist1 z y := by
        exact_mod_cast torusDist1_triangle x z y
      have hzx : (torusDist1 x z : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hz
      linarith only [hh, hzx, torusDist1_le_two_dist z y]
    apply mul_le_mul_of_nonneg_left _ (smoothing_entry_nonneg x z)
    refine (hG z).2.trans ?_
    apply (div_le_div_iff₀ (by positivity [Real.sqrt_nonneg (∑ k, (cdist (z k) (y k) : ℝ) ^ 2)])
      (by positivity)).mpr
    have hh : (1 + (torusDist1 x y : ℝ)) ^ 2 ≤ (4 * (1 + torusDist z y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hdist, Real.sqrt_nonneg (∑ k,
        (cdist (z k) (y k) : ℝ) ^ 2)]) 2
    nlinarith only [mul_le_mul_of_nonneg_left hh hC.le]
  have hsum : ∑ z, smoothing L x z * G z y ≤ 16 * C / (1 + (torusDist1 x y : ℝ)) ^ 2 := by
    refine (Finset.sum_le_sum fun z _ => hterm z).trans_eq ?_
    rw [← Finset.sum_mul, smoothing_row_sum, one_mul]
  have hsum₀ : 0 ≤ ∑ z, smoothing L x z * G z y := Finset.sum_nonneg fun z _ =>
    mul_nonneg (smoothing_entry_nonneg x z) (hG z).1
  rw [fineCovariance_eq ν t hνpos ht.1 (μ := μ) rfl (a := a) rfl ha0]
  change 0 ≤ a⁻¹ * (∑ z, smoothing L x z * G z y) ∧
    a⁻¹ * (∑ z, smoothing L x z * G z y) ≤ _
  refine ⟨mul_nonneg (inv_nonneg.mpr ha0.le) hsum₀, ?_⟩
  have hai : a⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ ha0).mpr (by linarith only [ha])
  exact (mul_le_mul hai hsum hsum₀ (by norm_num)).trans_eq (by ring)

end Phi44.Proofs
