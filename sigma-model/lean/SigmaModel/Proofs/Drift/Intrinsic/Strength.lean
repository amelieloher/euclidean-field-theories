module

public import SigmaModel.Statements.Drift.Intrinsic
import SigmaModel.Proofs.Model.Level.LevelSmooth
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Intrinsic strength from the finite-side estimate

`DriftIntrinsicStrength.Stmt` identifies the stiffness limit of L332–L337 as required
by L349. The argument uses eventual prefix admissibility at L2664 and the vanishing
error at L2675–L2678.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel

private theorem stepM_positive {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ (L : ℝ))
    {H : ℝ} (hH : 1 < H) (k : ℕ) : 0 < stepM n L H k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hGamma : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL)) (by positivity)
  have hstepH : 1 < stepH n L H k :=
    hH.trans_le (le_add_of_nonneg_right (mul_nonneg hGamma (Nat.cast_nonneg k)))
  exact Nat.ceil_pos.mpr (pow_pos (Real.log_pos hstepH) 2)

private theorem eventually_admissible_sides {L j : ℕ} (hL : 1 ≤ (L : ℝ))
    (threshold : ℕ → ℝ) :
    ∀ᶠ w : ℕ in atTop, ∀ i ≤ j, threshold i ≤ (L : ℝ) ^ (j - i) * (w + 3 : ℕ) := by
  have hcast : Tendsto (fun w : ℕ => ((w + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hfin : ∀ᶠ w : ℕ in atTop, ∀ i : Fin (j + 1), threshold i ≤ ((w + 3 : ℕ) : ℝ) :=
    eventually_all.mpr fun i => hcast.eventually (eventually_ge_atTop (threshold i))
  filter_upwards [hfin] with w hw i hi
  exact (hw ⟨i, Nat.lt_succ_of_le hi⟩).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hL))

private theorem tendsto_side_error {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (C : ℝ) :
    Tendsto (fun w : ℕ => C * Real.exp (-(c * (w + 3 : ℕ) / m))) atTop (𝓝 0) := by
  have hcast : Tendsto (fun w : ℕ => ((w + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hdecay : Tendsto (fun w : ℕ => -(c * (w + 3 : ℕ) / m)) atTop atBot := by
    simpa only [div_mul_eq_mul_div, neg_div, neg_mul] using
      hcast.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hm)
  simpa only [Function.comp_apply, mul_zero] using
    (Real.tendsto_exp_atBot.comp hdecay).const_mul C

theorem DriftIntrinsicStrength.proof : DriftIntrinsicStrength.Stmt := by
  intro n hn φ hφ L _ hL C_L c C H β _ hc _ hH hβ
  dsimp only
  intro b hb₀ hbpos hside
  let N := gridTop n L H β
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hβpos : 0 < β := zero_lt_one.trans (hH.trans_le hβ)
  refine ⟨hb₀, fun j hj => ⟨hbpos j hj, ?_, ?_⟩⟩
  · intro w _ hw
    exact LevelSmooth.proof n hn φ hφ L hL β hβpos w hw j b
      (fun i hi => hbpos i (hi.le.trans hj))
  · intro e v h
    have hm : (0 : ℝ) < stepM n L H (N - j) := by
      exact_mod_cast stepM_positive hn hL₁ hH (N - j)
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    refine squeeze_zero' (Eventually.of_forall fun w => abs_nonneg _) ?_
      (tendsto_side_error hc hm C)
    filter_upwards [eventually_admissible_sides (j := j) hL₁
      (fun i => C_L * stepM n L H (N - i))] with w hw
    exact hside j hj (w + 3) hw e v h

end SigmaModel
