module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.FlowEnergy
import Phi44Eps.Proofs.Foundations.Reversible.Flow.RadialCutoff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-horizon solutions with continuous additive forcing

A radial cutoff permits Picard–Lindelöf on a fixed time interval. The one-sided drift estimate gives a bound
independent of the radius of the cutoff.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set Metric Filter InnerProductSpace
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E] [FiniteDimensional ℝ E]

private theorem semigroupClipped_exists {b : E → E} (hb : ContDiff ℝ 1 b)
    {w : ℝ → E} (hw : Continuous w) {R T M : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hwb : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ M) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt y (b (semigroupRadialCutoff R hR (y t) + w t)) (Icc 0 T) t := by
  let B := closedBall (0 : E) (R + M)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) (z : E) : semigroupRadialCutoff R hR z + w t ∈ B := by
    rw [show B = closedBall (0 : E) (R + M) from rfl, mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add (semigroupRadialCutoff_norm_le hR z) (hwb t ht))
  obtain ⟨L, hL⟩ := hB.bddAbove_image hb.continuous.norm.continuousOn
  obtain ⟨K, hK⟩ := hB.bddAbove_image (hb.continuous_fderiv (by simp)).norm.continuousOn
  let L' : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  let K' : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith K' b B :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => hb.differentiable (by simp) z)
      (fun z hz => NNReal.coe_le_coe.mp
        ((hK ⟨z, hz, rfl⟩).trans (le_max_left _ _))) (convex_closedBall _ _)
  let T' : ℝ≥0 := ⟨T, hT⟩
  let f (t : ℝ) (z : E) := b (semigroupRadialCutoff R hR z + w t)
  have hPL : IsPicardLindelof f (⟨0, left_mem_Icc.2 hT⟩ : Icc 0 T) x
      (L' * T') 0 L' (K' * 2) := by
    constructor
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
      calc
        dist (f t u) (f t v) ≤ (K' : ℝ) *
            dist (semigroupRadialCutoff R hR u + w t) (semigroupRadialCutoff R hR v + w t) :=
          hLip.dist_le_mul _ (hm t ht u) _ (hm t ht v)
        _ ≤ ((K' * 2 : ℝ≥0) : ℝ) * dist u v := by
          rw [dist_add_right, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((semigroupRadialCutoff_lipschitz hR).dist_le_mul u v) K'.2
    · intro z _
      exact (hb.continuous.comp (continuous_const.add hw)).continuousOn
    · intro t ht z _
      exact (hL ⟨_, hm t ht z, rfl⟩).trans (le_max_left _ _)
    · change (L' : ℝ) * max (T - 0) (0 - 0) ≤ ((L' * T' : ℝ≥0) : ℝ) - 0
      simp only [NNReal.coe_mul, sub_zero, max_eq_left hT]
      exact le_rfl
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem semigroupClipped_drift_bound {b : E → E} {K R M : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R)
    (hb : ∀ x y, ⟪x - y, b x - b y⟫_ℝ ≤ K * ‖x - y‖ ^ 2)
    (x w : E) (hw : ‖b w‖ ≤ M) :
    ⟪x, b (semigroupRadialCutoff R hR x + w)⟫_ℝ ≤ K * ‖x‖ ^ 2 + M * ‖x‖ := by
  let r := R / max R ‖x‖
  have hp := hR.trans_le (le_max_left R ‖x‖)
  have hr : 0 < r := div_pos hR hp
  have hr₁ : r ≤ 1 := (div_le_one hp).2 (le_max_left _ _)
  have h := hb (r • x + w) w
  rw [add_sub_cancel_right, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr.le, mul_pow] at h
  have h₁ : ⟪x, b (r • x + w) - b w⟫_ℝ ≤ K * ‖x‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ ≤ K * (r ^ 2 * ‖x‖ ^ 2) := h
      _ ≤ r * (K * ‖x‖ ^ 2) := by
        rw [show r * (K * ‖x‖ ^ 2) = K * (r * ‖x‖ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le])
            (sq_nonneg _)) hK
  have h₂ : ⟪x, b w⟫_ℝ ≤ M * ‖x‖ := by
    rw [mul_comm M]
    exact (real_inner_le_norm x (b w)).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rw [inner_sub_right] at h₁
  change ⟪x, b (r • x + w)⟫_ℝ ≤ _
  linarith only [h₁, h₂]

/-- On every finite time interval the forced gradient ODE has a solution if the
Hessian has a uniform lower bound. No uniform upper Hessian bound is needed. -/
theorem semigroupForcedFinite_exists {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {K : ℝ} (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    {T : ℝ} (hT : 0 ≤ T) {w : ℝ → E} (hw : Continuous w) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt y (-∇ Ψ (y t + w t)) (Icc 0 T) t := by
  let b := fun y => -∇ Ψ y
  have hb : ContDiff ℝ 1 b := (Energy.contDiff_gradient hΨ (by norm_num)).neg
  let K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hdiss (u v : E) : ⟪u - v, b u - b v⟫_ℝ ≤ K' * ‖u - v‖ ^ 2 := by
    have h := semigroupHessian_gradient_sub hΨ hess u v
    have hk := mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg ‖u - v‖)
    change ⟪u - v, -∇ Ψ u - -∇ Ψ v⟫_ℝ ≤ _
    rw [show -∇ Ψ u - -∇ Ψ v = -(∇ Ψ u - ∇ Ψ v) by abel, inner_neg_right]
    linarith only [h, hk]
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hw.norm.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image
    (hb.continuous.comp hw).norm.continuousOn
  let a := 2 * K' + 1 + M ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let R := Real.sqrt ((1 + ‖x‖ ^ 2) * Real.exp (a * T)) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨y, hy₀, hy⟩ := semigroupClipped_exists hb hw hR hT
    (fun t ht => hW ⟨t, ht, rfl⟩) x
  let F (t : ℝ) := Real.exp (-a * t) * (1 + ‖y t‖ ^ 2)
  have hcy : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have hc : ContinuousOn F (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.add (hcy.norm.pow 2))
  have hD (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt F (Real.exp (-a * t) *
        (2 * ⟪y t, b (semigroupRadialCutoff R hR (y t) + w t)⟫_ℝ - a * (1 + ‖y t‖ ^ 2))) t := by
    have hl := ((hasDerivAt_id t).const_mul (-a)).exp
    have hr := ((hy t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).norm_sq.const_add 1
    have he := hl.mul hr
    simp only [id_eq, mul_one] at he
    convert he using 1
    ring
  have hm : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hD t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hD t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have h := semigroupClipped_drift_bound hK' hR hdiss (y t) (w t)
        (hM ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
      dsimp [a]
      nlinarith only [h, sq_nonneg (M - ‖y t‖), hK', sq_nonneg ‖y t‖,
        mul_nonneg (sq_nonneg M) (sq_nonneg ‖y t‖)]
  refine ⟨y, hy₀, fun t ht => ?_⟩
  have hf : F t ≤ 1 + ‖x‖ ^ 2 := by
    simpa only [F, hy₀, mul_zero, Real.exp_zero, one_mul] using
      hm (left_mem_Icc.mpr hT) ht ht.1
  have h := mul_le_mul_of_nonneg_left hf (Real.exp_pos (a * t)).le
  have he : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
    rw [← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero]
  dsimp [F] at h
  rw [← mul_assoc, he, one_mul] at h
  have hbound : ‖y t‖ ≤ R := by
    have hsq : ‖y t‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * Real.exp (a * T) := by
      calc
        _ ≤ Real.exp (a * t) * (1 + ‖x‖ ^ 2) := by linarith only [h]
        _ ≤ _ := by
          rw [mul_comm (1 + ‖x‖ ^ 2)]
          gcongr
          exact ht.2
    exact (Real.le_sqrt_of_sq_le hsq).trans (le_add_of_nonneg_right zero_le_one)
  simpa only [b, semigroupRadialCutoff_eq hR hbound] using hy t ht

end Phi44Eps.Proofs.Reversible.Flow
