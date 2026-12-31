module

public import Phi44.Proofs.S7.Ref.WalkEstimate
import Phi44.Proofs.S7.Ref.HeatSums
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The massive Green function on the finite torus

Paper lines 708–715. The stochastic-matrix resolvent gives an absolutely
convergent sum of periodized random-walk kernels.
-/

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace Phi44.Proofs

private noncomputable def walkMatrix (N : ℕ) [NeZero N] : Matrix (TorusSite N) (TorusSite N) ℝ :=
  1 + (8 : ℝ)⁻¹ • laplacian N

private theorem walkMatrix_apply (N : ℕ) [NeZero N] (x y : TorusSite N) :
    walkMatrix N x y = (8 : ℝ)⁻¹ * ∑ k,
      ((if y = x + unitSite k then 1 else 0) + (if y = x - unitSite k then 1 else 0)) := by
  classical
  by_cases h : y = x
  · subst y
    simp only [walkMatrix, laplacian, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, ite_true]
    ring
  · have hh : x ≠ y := Ne.symm h
    simp only [walkMatrix, laplacian, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, h, hh, ite_false, sub_zero, zero_add]

private theorem walkMatrix_nonneg {N : ℕ} [NeZero N] (x y : TorusSite N) :
    0 ≤ walkMatrix N x y := by
  rw [walkMatrix_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => add_nonneg
    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

private theorem walkMatrix_row_sum {N : ℕ} [NeZero N] (x : TorusSite N) :
    ∑ y, walkMatrix N x y = 1 := by
  classical
  simp only [walkMatrix_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

private theorem walkMatrix_norm_le_one (N : ℕ) [NeZero N] : ‖walkMatrix N‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  apply NNReal.coe_le_one.mpr
  apply Finset.sup_le
  intro x _
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum, NNReal.coe_one]
  simpa only [coe_nnnorm, Real.norm_of_nonneg (walkMatrix_nonneg x _)] using
    (walkMatrix_row_sum x).le

private theorem walkMatrix_pow_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x y : TorusSite N) :
    0 ≤ (walkMatrix N ^ n) x y := by
  induction n generalizing x y with
  | zero =>
    classical
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (walkMatrix_nonneg z y)

private theorem ref_convolution_mul {N : ℕ} [NeZero N]
    {A B : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hA : IsConvolution A) (hB : IsConvolution B) : IsConvolution (A * B) := by
  intro a x y
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.addRight a)]
  simp only [Equiv.coe_addRight, hA a, hB a]

private theorem walkMatrix_pow_convolution (N : ℕ) [NeZero N] (n : ℕ) :
    IsConvolution (walkMatrix N ^ n) := by
  have hP : IsConvolution (walkMatrix N) := by
    intro a x y
    classical
    simp only [walkMatrix_apply, add_right_comm x a, add_left_inj, add_sub_right_comm]
  induction n with
  | zero =>
    classical
    intro a x y
    simp only [pow_zero, Matrix.one_apply, add_left_inj]
  | succ n ih => rw [pow_succ]; exact ref_convolution_mul ih hP

private theorem massive_neumann (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t)
    (x y : TorusSite N) :
    HasSum (fun j : ℕ => (8 + t)⁻¹ * (8 / (8 + t)) ^ j * (walkMatrix N ^ j) x y)
      ((-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))⁻¹ x y) := by
  let δ := (8 + t)
  let α := 8 / δ
  let Q : Matrix (TorusSite N) (TorusSite N) ℝ := α • walkMatrix N
  let A := -laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hα : 0 < α := div_pos (by norm_num) hδ
  have hα1 : α < 1 := (div_lt_one hδ).mpr (by dsimp only [δ]; linarith)
  have hQ : ‖Q‖ < 1 := by
    unfold Q
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    exact ((mul_le_mul_of_nonneg_left (walkMatrix_norm_le_one N) hα.le).trans_eq (mul_one α)).trans_lt hα1
  let V := ∑' j : ℕ, Q ^ j
  have hAV : A * (δ⁻¹ • V) = 1 := by
    have hfact : A = δ • (1 - Q) := by
      unfold A Q walkMatrix
      rw [smul_sub, smul_smul, show δ * α = 8 by
        dsimp only [α]; rw [mul_div_cancel₀ _ hδ.ne'], smul_add, smul_smul]
      have hδ' : δ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) =
          (8 : ℝ) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) + t • 1 := add_smul .. 
      rw [hδ', mul_inv_cancel₀ (by norm_num : (8 : ℝ) ≠ 0), one_smul]
      abel
    rw [hfact, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    exact mul_neg_geom_series Q hQ
  have hAinv : A⁻¹ = δ⁻¹ • V := Matrix.inv_eq_right_inv hAV
  have hsum : HasSum (fun j : ℕ => Q ^ j) V := (summable_geometric_of_norm_lt_one hQ).hasSum
  let entry : Matrix (TorusSite N) (TorusSite N) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M => M x y
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_apply_apply x y }
  have hEval (M : Matrix (TorusSite N) (TorusSite N) ℝ) : entry M = M x y := rfl
  have hh := (hsum.mapL entry).mul_left δ⁻¹
  change HasSum (fun j => δ⁻¹ * α ^ j * (walkMatrix N ^ j) x y) (A⁻¹ x y)
  rw [hAinv]
  simpa only [hEval, Q, smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hh

private theorem walk_translate {N : ℕ} [NeZero N] (j : ℕ) (x y : TorusSite N) :
    (walkMatrix N ^ j) x y = (walkMatrix N ^ j) 0 (y - x) := by
  have h := walkMatrix_pow_convolution N j x 0 (y - x)
  rw [zero_add, sub_add_cancel] at h
  exact h

private theorem torusDist_translate_zero {N : ℕ} (x y : TorusSite N) :
    torusDist 0 (y - x) = torusDist x y := by
  simp only [torusDist, cdist, Pi.zero_apply, Pi.sub_apply, zero_sub, neg_sub, sub_zero]

/-- Massive Green function estimate for positive masses with bounded inverse
relative to the square of the torus side. -/
public theorem ref_massiveGreen_bound (hwalk : RandomWalkKernel.gaussianBound.Stmt)
    (htorus : RandomWalkKernel.torus.Stmt) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (t : ℝ), 0 < t → 1 / 2 ≤ t * (N : ℝ) ^ 2 →
      ∀ x y : TorusSite N,
        0 ≤ (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))⁻¹ x y ∧
        (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))⁻¹ x y ≤
          C / (1 + torusDist x y) ^ 2 := by
  obtain ⟨C, hC, M, hM, hwalk⟩ := torus_walk_pointwise hwalk htorus
  let K := 1 + C * (2 * max 1 C) + (M * 8 * C + 2 * M) * 4
  have hk : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hk, ?_⟩
  intro N _ t ht htN x y
  let d := torusDist x y
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  let δ := 8 + t
  let α := 8 / δ
  let f (j : ℕ) := δ⁻¹ * α ^ j * (walkMatrix N ^ j) x y
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ⁻¹ ≤ 1 / 8 := by
    rw [one_div]
    exact (inv_le_inv₀ hδ (by norm_num : (0 : ℝ) < 8)).mpr (by dsimp only [δ]; linarith)
  have hα : 0 < α := div_pos (by norm_num) hδ
  have hα1 : α < 1 := (div_lt_one hδ).mpr (by dsimp only [δ]; linarith)
  have hf₀ (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (pow_nonneg hα.le _)) (walkMatrix_pow_nonneg N j x y)
  have hf := massive_neumann N ht x y
  change HasSum f _ at hf
  rw [← hf.tsum_eq]
  refine ⟨tsum_nonneg hf₀, ?_⟩
  have h0 : f 0 ≤ (1 / 8) / (1 + d) ^ 2 := by
    classical
    simp only [f, pow_zero, mul_one, Matrix.one_apply]
    by_cases hxy : x = y
    · subst y
      have hd0 : d = 0 := by simp [d, torusDist, cdist, ZMod.val_zero]
      rw [ite_eq_left rfl, mul_one, hd0]
      simpa only [add_zero, one_pow, div_one] using hδ1
    · rw [ite_eq_right hxy, mul_zero]; positivity
  let U := d ^ 2 / C
  let V := (N : ℝ) ^ 2 / (8 * C)
  let g (u : ℝ) (n : ℕ) := ((n + 1 : ℕ) : ℝ)⁻¹ ^ 2 * Real.exp (-u / ((n + 1 : ℕ) : ℝ))
  have hU := ref_heat_time_sum U (by dsimp only [U]; positivity)
  have hV := ref_heat_time_sum V (by dsimp only [V]; positivity)
  have hgeom := (summable_geometric_of_lt_one hα.le hα1).mul_left δ⁻¹
  have hgeom' := (summable_nat_add_iff (f := fun n => δ⁻¹ * α ^ n) 1).2 hgeom
  have hpeak (n : ℕ) : f (n + 1) ≤ (C / 8) * g U n + (M / 8) * g V n +
      (M / (N : ℝ) ^ 4) * (δ⁻¹ * α ^ (n + 1)) := by
    have hh := hwalk N (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (y - x)
    change (walkMatrix N ^ (n + 1)) 0 (y - x) ≤ _ at hh
    rw [← walk_translate, torusDist_translate_zero] at hh
    have hpow : α ^ (n + 1) ≤ 1 := pow_le_one₀ hα.le hα1.le
    have hD : δ⁻¹ * α ^ (n + 1) ≤ 1 / 8 := mul_le_of_le_one_right (inv_nonneg.mpr hδ.le) hpow
      |>.trans hδ1
    have ht₁ := mul_le_mul_of_nonneg_left hh
      (mul_nonneg (inv_nonneg.mpr hδ.le) (pow_nonneg hα.le (n + 1)))
    dsimp only [f, g, U, V, d]
    simp only [neg_div, div_div]
    simp only [mul_add] at ht₁
    refine ht₁.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · refine (mul_le_mul_of_nonneg_right hD (by positivity)).trans_eq (by ring)
    · refine (mul_le_mul_of_nonneg_right hD (by positivity)).trans_eq (by ring)
    · exact le_of_eq (mul_comm _ _)
  have htailS := (hU.1.mul_left (C / 8)).add (hV.1.mul_left (M / 8)) |>.add
    (hgeom'.mul_left (M / (N : ℝ) ^ 4))
  have htail := ((summable_nat_add_iff (f := f) 1).2 hf.summable).tsum_le_tsum hpeak htailS
  have hgeo : (∑' n : ℕ, δ⁻¹ * α ^ (n + 1)) ≤ t⁻¹ := by
    have h := hgeom.tsum_eq_zero_add
    have he : (∑' n : ℕ, δ⁻¹ * α ^ n) = t⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hα.le hα1]
      dsimp only [α, δ]
      field_simp [ht.ne', show (8 : ℝ) + t ≠ 0 by positivity]
      ring
    rw [he] at h
    linarith only [h, show 0 ≤ δ⁻¹ * α ^ 0 by positivity]
  rw [Summable.tsum_add (by exact (hU.1.mul_left _).add (hV.1.mul_left _))
    (hgeom'.mul_left _), Summable.tsum_add (hU.1.mul_left _) (hV.1.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at htail
  have htail' : (∑' n, f (n + 1)) ≤ C / (1 + U) + M / (1 + V) + M / (N : ℝ) ^ 4 * t⁻¹ := by
    refine htail.trans (add_le_add (add_le_add ?_ ?_)
      (mul_le_mul_of_nonneg_left hgeo (by positivity)))
    · exact (mul_le_mul_of_nonneg_left hU.2 (by positivity)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left hV.2 (by positivity)).trans_eq (by ring)
  -- Convert the time sums into the Green-function spatial bound.
  have hdN : d ≤ N := by
    unfold d torusDist
    apply (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _, ?_⟩
    have hcoord (k : Fin 4) : (cdist (x k) (y k) : ℝ) ≤ (N : ℝ) / 2 := by
      have hh := Nat.le_div_two_iff_mul_two_le.mp ((x k - y k).natAbs_valMinAbs_le)
      rw [cdist_eq_valMinAbs]
      exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast hh)
    calc
      _ ≤ ∑ _ : Fin 4, ((N : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hcoord k) 2
      _ = _ := by simp; ring
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne _)
  have hdistN : (1 + d) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + d) (show 1 + d ≤ 2 * N by linarith only [hdN, hN1]) 2
    nlinarith only [hh]
  have hdistU : (1 + d) ^ 2 ≤ (2 * max 1 C) * (1 + U) := by
    have h₁ := le_max_left 1 C
    have h₂ := le_max_right 1 C
    dsimp only [U]
    have hn := mul_le_mul_of_nonneg_right h₂ (div_nonneg (sq_nonneg d) hC.le)
    rw [mul_div_cancel₀ _ hC.ne'] at hn
    nlinarith only [h₁, hn, sq_nonneg (d - 1)]
  have heU : C / (1 + U) ≤ (C * (2 * max 1 C)) / (1 + d) ^ 2 := by
    apply (div_le_div_iff₀ (by dsimp [U]; positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hdistU hC.le]
  have heV : M / (1 + V) ≤ (M * (8 * C)) / (N : ℝ) ^ 2 := by
    dsimp only [V]
    apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hN0)).mpr
    have he : (M * (8 * C)) * (1 + (N : ℝ) ^ 2 / (8 * C)) =
        M * (8 * C) + M * (N : ℝ) ^ 2 := by
      field_simp [hC.ne']
    rw [he]
    linarith only [show 0 ≤ M * (8 * C) by positivity]
  have heG : M / (N : ℝ) ^ 4 * t⁻¹ ≤ (2 * M) / (N : ℝ) ^ 2 := by
    have htt : t⁻¹ ≤ 2 * (N : ℝ) ^ 2 :=
      (inv_le_iff_one_le_mul₀ ht).mpr (by nlinarith only [htN])
    exact (mul_le_mul_of_nonneg_left htt (by positivity)).trans_eq (by
      field_simp [hN0.ne'])
  have hextra : M / (1 + V) + M / (N : ℝ) ^ 4 * t⁻¹ ≤
      ((M * 8 * C + 2 * M) * 4) / (1 + d) ^ 2 := by
    refine (add_le_add heV heG).trans ?_
    rw [← add_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos hN0) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hdistN (show 0 ≤ M * (8 * C) + 2 * M by positivity)]
  rw [hf.summable.tsum_eq_zero_add]
  refine (add_le_add h0 htail').trans ?_
  have htot := add_le_add heU hextra
  rw [add_assoc] at *
  refine (add_le_add le_rfl htot).trans ?_
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  dsimp only [K]
  nlinarith only [hM]

end Phi44.Proofs
