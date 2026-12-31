module

public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Proofs.Moves.Flow.Projected
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # CompactNoiseFlowDrop
P2:L1716–1720. The squared chord obeys a scalar differential equation along the projected flow.
-/

public section

open Set SigmaModel.Compact
open scoped InnerProductSpace

namespace SigmaModel
namespace CompactNoiseFlowDrop

private noncomputable def halfChord {n : ℕ} (u V : Sph n) (t : ℝ) : ℝ :=
  ‖projectedFlow 1 t u V - (u : Amb n)‖ ^ 2 / 2

private theorem halfChord_deriv {n : ℕ} (hn : 3 ≤ n) (u V : Sph n) (t : ℝ) :
    HasDerivAt (halfChord u V) (-halfChord u V t * (2 - halfChord u V t)) t := by
  let c : ℝ → ℝ := fun r => inner ℝ (u : Amb n) (projectedFlow 1 r u V)
  have hs (r : ℝ) : halfChord u V r = 1 - c r := by
    obtain ⟨f, hf, _, _⟩ := CompactProjectedFlow.proof n hn 1 r u
    have hu : ‖(u : Amb n)‖ = 1 := by simp
    have hv : ‖(f V : Amb n)‖ = 1 := by simp
    rw [halfChord, ← hf V, norm_sub_sq_real, hv, hu, real_inner_comm]
    simp only [c, ← hf V]
    ring
  obtain ⟨f, hf, _, hd⟩ := CompactProjectedFlow.proof n hn 1 t u
  have hvel := hd V
  rw [one_smul, hf V] at hvel
  have hu : inner ℝ (u : Amb n) (u : Amb n) = 1 := by simp
  have hc : HasDerivAt c (1 - c t ^ 2) t := by
    refine ((hasDerivAt_const t (u : Amb n)).inner ℝ hvel).congr_deriv ?_
    simp only [inner_zero_left, add_zero, inner_sub_right, real_inner_smul_right, hu, c]
    ring
  rw [funext hs]
  exact ((hasDerivAt_const t (1 : ℝ)).sub hc).congr_deriv (by ring)

private theorem halfChord_nonneg {n : ℕ} (u V : Sph n) (t : ℝ) :
    0 ≤ halfChord u V t := by
  unfold halfChord
  positivity

private theorem halfChord_le_two {n : ℕ} (hn : 3 ≤ n) (u V : Sph n) (t : ℝ) :
    halfChord u V t ≤ 2 := by
  obtain ⟨f, hf, _, _⟩ := CompactProjectedFlow.proof n hn 1 t u
  have hb : ‖(f V : Amb n) - (u : Amb n)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp; norm_num)
  rw [halfChord, ← hf V]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  linarith

private theorem halfChord_bounds {n : ℕ} (hn : 3 ≤ n) (u V : Sph n)
    {t : ℝ} (ht : 0 ≤ t) :
    halfChord u V 0 * Real.exp (-2 * t) ≤ halfChord u V t ∧
      halfChord u V t ≤ halfChord u V 0 := by
  let s := halfChord u V
  have hs (r : ℝ) := halfChord_deriv hn u V r
  have hanti : Antitone s := by
    apply antitone_of_deriv_nonpos (fun r => (hs r).differentiableAt)
    intro r
    rw [(hs r).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (halfChord_nonneg u V r))
      (sub_nonneg.mpr (halfChord_le_two hn u V r))
  let f : ℝ → ℝ := fun r => s r * Real.exp (2 * r)
  have hf (r : ℝ) : HasDerivAt f (s r ^ 2 * Real.exp (2 * r)) r := by
    refine ((hs r).mul ((hasDerivAt_id r).const_mul (2 : ℝ)).exp).congr_deriv ?_
    simp only [id_eq]
    ring
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun r => (hf r).differentiableAt)
    intro r
    rw [(hf r).deriv]
    positivity
  refine ⟨?_, hanti ht⟩
  have h := hmono ht
  simp only [f, mul_zero, Real.exp_zero, mul_one] at h
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h

private theorem halfChord_deriv_le {n : ℕ} (hn : 3 ≤ n) (u V : Sph n)
    {δ t : ℝ} (hδ : δ ^ 2 / 2 ≤ halfChord u V 0) (hsmall : halfChord u V 0 ≤ 1)
    (ht : 0 ≤ t) (htmax : t ≤ Real.log 2) :
    deriv (halfChord u V) t ≤ -δ ^ 2 / 8 := by
  obtain ⟨hlower, hupper⟩ := halfChord_bounds hn u V ht
  have hexp : 1 / 4 ≤ Real.exp (-2 * t) := by
    calc
      1 / 4 = Real.exp (-2 * Real.log 2) := by
        rw [show -2 * Real.log 2 = -(Real.log 2 + Real.log 2) by ring,
          Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
        norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hs : δ ^ 2 / 8 ≤ halfChord u V t := by
    calc
      δ ^ 2 / 8 = (δ ^ 2 / 2) * (1 / 4) := by ring
      _ ≤ halfChord u V 0 * Real.exp (-2 * t) :=
        mul_le_mul hδ hexp (by norm_num) (halfChord_nonneg u V 0)
      _ ≤ _ := hlower
  have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ 2 - halfChord u V t by linarith)
    (halfChord_nonneg u V t)
  rw [(halfChord_deriv hn u V t).deriv]
  linarith

end CompactNoiseFlowDrop

open CompactNoiseFlowDrop in
theorem CompactNoiseFlowDrop.proof : CompactNoiseFlowDrop.Stmt := by
  intro n hn δ ν t₀ hδ _ hν ht₀ htmax u V hlow hhigh
  change (∀ t, 0 ≤ t → t ≤ t₀ →
    HasDerivAt (halfChord u V) (-halfChord u V t * (2 - halfChord u V t)) t ∧
      halfChord u V 0 * Real.exp (-2 * t) ≤ halfChord u V t ∧
      halfChord u V t ≤ halfChord u V 0) ∧
    (∀ t, 0 ≤ t → t ≤ t₀ → halfChord u V t - halfChord u V 0 ≤ -δ ^ 2 * t / 8)
  refine ⟨fun t ht _ => ⟨halfChord_deriv hn u V t, halfChord_bounds hn u V ht⟩, ?_⟩
  have hzero : halfChord u V 0 = ‖(u : Amb n) - (V : Amb n)‖ ^ 2 / 2 := by
    simp [halfChord, projectedFlow, norm_sub_rev (V : Amb n) (u : Amb n)]
  have hinit : δ ^ 2 / 2 ≤ halfChord u V 0 := by
    rw [hzero]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ.le hlow 2) (by norm_num)
  have hsmall : halfChord u V 0 ≤ 1 := by
    rw [hzero]
    have hs := pow_le_pow_left₀ (norm_nonneg _) (hhigh.trans hν.le) 2
    rw [Real.sq_sqrt (by norm_num)] at hs
    linarith
  intro t ht ht'
  have hd : Differentiable ℝ (halfChord u V) :=
    fun r => (halfChord_deriv hn u V r).differentiableAt
  have hb (r : ℝ) (hr : r ∈ interior (Icc 0 t₀)) :
      deriv (halfChord u V) r ≤ -δ ^ 2 / 8 :=
    halfChord_deriv_le hn u V hinit hsmall (interior_subset hr).1
      ((interior_subset hr).2.trans htmax)
  have h := (convex_Icc (0 : ℝ) t₀).image_sub_le_mul_sub_of_deriv_le
    hd.continuous.continuousOn hd.differentiableOn hb 0 ⟨le_rfl, ht₀.le⟩ t ⟨ht, ht'⟩ ht
  calc
    _ ≤ (-δ ^ 2 / 8) * (t - 0) := h
    _ = _ := by ring

end SigmaModel
