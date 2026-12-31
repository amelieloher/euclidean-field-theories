module

public import Phi44.Proofs.S1314.ColField.Intertwine
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Proofs.S1011.Cov.BlockProduct
import Phi44.Proofs.S1011.Block.Chain
import Phi44.Proofs.S1011.Block.SpinComparison
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Ref.ProfileTranslation
import Phi44.Proofs.S1314.Cubic.FieldMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The smoothed block cutoff and its spin moment

The cutoff at paper lines 5204 and 5209 is the adjoint of the
centered block observation, multiplied by the cube of its width.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix Topology

namespace Phi44.Proofs.ColField

private theorem smoothing_entries {L : ℕ} [NeZero L] (x z : TorusSite L) :
    smoothing L x z = (7 / 8 : ℝ) * (if z = x then 1 else 0) +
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

private theorem smoothing_nonneg {L : ℕ} [NeZero L] (x z : TorusSite L) :
    0 ≤ smoothing L x z := by
  rw [smoothing_entries]
  positivity

private theorem smoothing_column_sum {L : ℕ} [NeZero L] (x : TorusSite L) :
    ∑ z, smoothing L z x = 1 := by
  simp_rw [smoothing_entries, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp (k : Fin 4) : ∑ z : TorusSite L, (if x = z + unitSite k then 1 else 0 : ℝ) = 1 := by
    rw [← Equiv.sum_comp (Equiv.addRight (-(unitSite k))) (fun z : TorusSite L =>
      (if x = z + unitSite k then 1 else 0 : ℝ))]
    simp
  have hm (k : Fin 4) : ∑ z : TorusSite L, (if x = z - unitSite k then 1 else 0 : ℝ) = 1 := by
    rw [← Equiv.sum_comp (Equiv.addRight (unitSite k)) (fun z : TorusSite L =>
      (if x = z - unitSite k then 1 else 0 : ℝ))]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_comm (t := (Finset.univ : Finset (Fin 4))),
    Finset.sum_comm (t := (Finset.univ : Finset (Fin 4)))]
  simp only [hp, hm, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem smoothing_local {L : ℕ} [NeZero L] (x z : TorusSite L) :
    smoothing L z x ≠ 0 → (torusDist1 x z : ℝ) ≤ 1 := by
  intro h
  by_contra hn
  have hne : x ≠ z := by
    intro he
    subst z
    apply hn
    simp [torusDist1, cdist]
  have hplus (k : Fin 4) : x ≠ z + unitSite k := by
    intro he
    subst x
    exact hn (by simpa only [one_nsmul, Nat.cast_one] using torusDist1_unit_nsmul_le z 1 k)
  have hminus (k : Fin 4) : x ≠ z - unitSite k := by
    intro he
    subst x
    have hh := torusDist1_unit_nsmul_le (z - unitSite k) 1 k
    rw [one_nsmul, sub_add_cancel, torusDist1_symm, Nat.cast_one] at hh
    exact hn hh
  exact h (by simp only [smoothing_entries, hne, hplus, hminus, ite_false, add_zero,
    Finset.sum_const_zero, mul_zero])

private theorem inBlock_of_graph_dist {s N : ℕ} (x : TorusSite (s * N))
    (h : (torusDist1 x 0 : ℝ) < (s : ℝ) / 2) : inBlock s (0 : TorusSite N) x := by
  have he : scaleSite s (0 : TorusSite N) = 0 := by
    funext j
    simp [scaleSite]
  unfold inBlock
  rw [he]
  refine (Nat.cast_le.mpr ?_).trans_lt h
  unfold torusDistInf torusDist1
  exact Finset.sup_le fun j _ => Finset.single_le_sum (f := fun k => cdist (x k) ((0 : TorusSite (s * N)) k)) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)

/-- Coefficients of the linear source in (5129), on the original
spin torus. The matrix row is exactly (B\mathbf 1_U). -/
@[expose] public noncomputable def blockCutoff {L s N : ℕ} [NeZero L]
    (hL : L = s * N) (x : TorusSite L) : ℝ :=
  ∑ z : TorusSite L, (if inBlock s (0 : TorusSite N) (castSite hL z) then 1 else 0) *
    smoothing L z x

/-- The cutoff takes values in the unit interval and is one in
the central part of the block. -/
public theorem blockCutoff_bounds {L s N : ℕ} [NeZero L] (hL : L = s * N)
    (x : TorusSite L) : (0 ≤ blockCutoff hL x ∧ blockCutoff hL x ≤ 1) ∧
    ((torusDist1 x 0 : ℝ) < (s : ℝ) / 2 - 1 → blockCutoff hL x = 1) := by
  classical
  constructor
  · constructor
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (smoothing_nonneg z x)
    · rw [← smoothing_column_sum x]
      exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_left (smoothing_nonneg z x) (by split <;> norm_num)
  · intro hx
    rw [← smoothing_column_sum x]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : smoothing L z x = 0
    · simp [hz]
    have hdz : (torusDist1 z 0 : ℝ) ≤ (torusDist1 z x : ℝ) + (torusDist1 x 0 : ℝ) := by
      exact_mod_cast torusDist1_triangle z x 0
    have he := smoothing_local x z hz
    rw [torusDist1_symm] at he
    have hdz' : (torusDist1 (castSite hL z) 0 : ℝ) < (s : ℝ) / 2 := by
      have hh : torusDist1 (castSite hL z) 0 = torusDist1 z 0 := by cases hL; rfl
      rw [hh]
      linarith only [hdz, he, hx]
    rw [ite_eq_left (inBlock_of_graph_dist _ hdz'), one_mul]

private theorem block_observation_source {b Q M : ℕ} [NeZero b] [NeZero Q] (ho : Odd b)
    (m : ℕ) (hm : m ≤ M) :
    let L := levelSide Q b M 0
    let s := b ^ m
    let hL := covariance_levelSide_split b Q M m hm
    ∀ φ : TorusField L,
      spinLinear (fun x => (blockCutoff hL x : ℂ)) φ =
        (((s : ℝ) ^ 3 * (covariance_blockProduct b Q M m hm *ᵥ (smoothing L *ᵥ φ)) 0 : ℝ) : ℂ) := by
  intro L s hL φ
  have hs : (0 : ℝ) < s := by
    exact_mod_cast (pow_pos (Nat.pos_of_ne_zero (NeZero.ne b)) m)
  rw [covariance_blockProduct_eq b Q M ho m hm]
  have hcast (z : TorusSite L) : siteCast (covariance_levelSide_split b Q M m hm) z = castSite hL z := by
    suffices ∀ {i j : ℕ} (h : i = j) (z : TorusSite i), siteCast h z = castSite h z from
      this hL z
    intro i j h z
    subst j
    rfl
  change ∑ x, (blockCutoff hL x : ℂ) * (φ x : ℂ) =
    (((s : ℝ) ^ 3 *
      ∑ z, blockAvg s (levelSide Q b M m) 0 (siteCast (covariance_levelSide_split b Q M m hm) z) *
        (smoothing L *ᵥ φ) z : ℝ) : ℂ)
  simp_rw [hcast]
  have he (z : TorusSite L) : (s : ℝ) ^ 3 * blockAvg s (levelSide Q b M m) 0 (castSite hL z) =
      if inBlock s (0 : TorusSite (levelSide Q b M m)) (castSite hL z) then 1 else 0 := by
    simp only [blockAvg, Matrix.of_apply, mul_ite, mul_zero]
    rw [mul_inv_cancel₀ (pow_ne_zero _ hs.ne')]
  have hreal : (∑ x, blockCutoff hL x * φ x) =
      (s : ℝ) ^ 3 * ∑ z, blockAvg s (levelSide Q b M m) 0 (castSite hL z) * (smoothing L *ᵥ φ) z := by
    simp only [blockCutoff, Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, he]
    exact Finset.sum_comm
  exact_mod_cast hreal

/-- The uniform fourth-moment input for (5129). The sixth-moment
bound is convenient because the chain already provides it by Jensen. -/
public theorem block_source_fourth
    (hLaw : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g B : ℝ} (hg : 0 < g) (ho : Odd b) (hB : 0 < B)
    (hS3 : SubGaussianMoments b Q M B mass g M)
    (m : ℕ) (hm : m ≤ M) :
    let hL := covariance_levelSide_split b Q M m hm
    let X := spinLinear fun x => (blockCutoff hL x : ℂ)
    MemLp X 4 (spinLaw b Q M mass g) ∧
      eLpNorm X 4 (spinLaw b Q M mass g) ≤ ENNReal.ofReal ((B * Real.sqrt 6) * ((b : ℝ) ^ m) ^ 3) := by
  intro hL X
  let L := levelSide Q b M 0
  let μ := spinLaw b Q M mass g
  let U (φ : TorusField L) :=
    (covariance_blockProduct b Q M m hm *ᵥ (smoothing L *ᵥ φ)) 0
  let B₆ := B * Real.sqrt 6
  have hB₆ : 0 ≤ B₆ := by positivity
  let : IsProbabilityMeasure μ := (hLaw b Q M mass g hg).1.isProbabilityMeasure
  obtain ⟨hl, hp⟩ := hS3 6 (by norm_num)
  have hl6 (j : ℕ) (hj : j ≤ M) (i : TorusSite (levelSide Q b M j)) :
      MemLp (fun φ => φ i) 6 (levelLaw b Q M mass g j) ∧
        eLpNorm (fun φ => φ i) 6 (levelLaw b Q M mass g j) ≤ ENNReal.ofReal B₆ :=
    block_memLp_six_of_enorm (measurable_pi_apply i) B₆ (hl j hj i)
  have hs6 (i : TorusSite L) : MemLp (fun φ => φ i) 6 μ :=
    (block_memLp_six_of_enorm (measurable_pi_apply i) B₆ (hp i)).1
  have h6 : (∫ φ, U φ ^ 6 ∂μ) ≤ B₆ ^ 6 :=
    (blockChain_sixth_le hLaw hg (fun j hj i => (hl6 j hj i).1) hs6 m hm
      (ContinuousLinearMap.proj 0)).trans
      (block_sixth_bound_of_eLpNorm (hl6 m hm 0).1 hB₆ (hl6 m hm 0).2)
  have hU : MemLp U 6 μ := by
    change MemLp (fun φ => (covariance_blockProduct b Q M m hm *ᵥ (smoothing L *ᵥ φ)) 0) 6 μ
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun i _ =>
      (memLp_finsetSum _ fun j _ => (hs6 j).const_mul _).const_mul _
  have hU6 : eLpNorm U 6 μ ≤ ENNReal.ofReal B₆ := by
    rw [hU.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    have hpow (x : ∀ i : TorusSite L, ℝ) : |U x| ^ (6 : ℝ) = U x ^ (6 : ℕ) := by
      exact (Real.rpow_natCast _ _).trans ((by decide : Even 6).pow_abs _)
    simp_rw [hpow]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h6 (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast B₆, ← Real.rpow_mul hB₆]
      norm_num)
  have hXeq : X = fun φ => (((↑(b ^ m) : ℝ) ^ 3 * U φ : ℝ) : ℂ) := funext (block_observation_source ho m hm)
  rw [hXeq]
  have hX6 := (hU.const_mul ((↑(b ^ m) : ℝ) ^ 3)).continuousLinearMap_comp Complex.ofRealCLM
  refine ⟨hX6.mono_exponent (by norm_num), (eLpNorm_le_eLpNorm_of_exponent_le (p := 4) (q := 6) (by norm_num)).trans ?_⟩
  have he : eLpNorm (fun φ => (((↑(b ^ m) : ℝ) ^ 3 * U φ : ℝ) : ℂ)) 6 μ =
      eLpNorm (fun φ => ((↑(b ^ m) : ℝ) ^ 3 * U φ : ℝ)) 6 μ :=
    eLpNorm_congr_norm_ae hX6.aestronglyMeasurable
      (hU.aestronglyMeasurable.const_mul _) (ae_of_all _ fun φ => Complex.norm_real _)
  rw [he]
  change eLpNorm (((↑(b ^ m) : ℝ) ^ 3) • U) 6 μ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  push_cast
  exact (mul_le_mul' le_rfl hU6).trans_eq (by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    exact mul_comm _ _)

end Phi44.Proofs.ColField
