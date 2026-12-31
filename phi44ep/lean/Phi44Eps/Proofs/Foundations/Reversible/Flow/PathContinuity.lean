module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.ForcedGlobal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity of the gradient diffusion in its driving path

The flow is continuous in the initial value and in the driving path, in the compact-open topology. On each
finite horizon one-sided monotonicity controls the difference of the shifted trajectories. Only a local
Lipschitz bound around the reference trajectory is used to estimate the change of the driver.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set Metric Filter InnerProductSpace
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem semigroupPerturbed_norm_sq {d d' : ℝ → E} {T K M : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt d (d' s) (Icc 0 T) s)
    (he : ∀ s ∈ Ioo 0 T, ⟪d s, d' s⟫_ℝ ≤ K * ‖d s‖ ^ 2 + M * ‖d s‖) :
    ‖d T‖ ^ 2 ≤ Real.exp ((2 * K + 1) * T) * (‖d 0‖ ^ 2 + T * M ^ 2) := by
  let a := 2 * K + 1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let F (s : ℝ) := Real.exp (-a * s) * ‖d s‖ ^ 2 - s * M ^ 2
  have hdc : ContinuousOn d (Icc 0 T) := fun s hs => (hd s hs).continuousWithinAt
  have hc : ContinuousOn F (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hdc.norm.pow 2)).sub (continuous_id.mul continuous_const).continuousOn
  have hD (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt F (Real.exp (-a * s) * (2 * ⟪d s, d' s⟫_ℝ - a * ‖d s‖ ^ 2) - M ^ 2) s := by
    have hl := ((hasDerivAt_id s).const_mul (-a)).exp
    have hr := ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).norm_sq
    have h := (hl.mul hr).sub ((hasDerivAt_id s).mul_const (M ^ 2))
    simp only [id_eq, mul_one, one_mul] at h
    convert h using 1
    ring
  have hm : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hD s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hD s hs).deriv]
      have h := he s hs
      have h₁ : 2 * ⟪d s, d' s⟫_ℝ - a * ‖d s‖ ^ 2 ≤ M ^ 2 := by
        dsimp [a]
        nlinarith only [h, sq_nonneg (M - ‖d s‖)]
      have h₂ : Real.exp (-a * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hs.1.le)
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₂ (sq_nonneg M)))
  have hb : Real.exp (-a * T) * ‖d T‖ ^ 2 ≤ ‖d 0‖ ^ 2 + T * M ^ 2 := by
    have h := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    simp only [F, mul_zero, Real.exp_zero, one_mul, zero_mul, sub_zero] at h
    exact sub_le_iff_le_add.mp h
  have h := mul_le_mul_of_nonneg_left hb (Real.exp_pos (a * T)).le
  have hProd : Real.exp (a * T) * Real.exp (-a * T) = 1 := by
    rw [← Real.exp_add, show a * T + -a * T = 0 by ring, Real.exp_zero]
  rwa [← mul_assoc, hProd, one_mul] at h

variable [CompleteSpace E] [FiniteDimensional ℝ E]

private theorem semigroupPerturbed_gradient_drift {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {K : ℝ} (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    {M : ℝ} (Y Z W W' : E)
    (hb : ‖∇ Ψ (Z + W') - ∇ Ψ (Z + W)‖ ≤ M) :
    ⟪Y - Z, -∇ Ψ (Y + W') - -∇ Ψ (Z + W)⟫_ℝ ≤
      max K 0 * ‖Y - Z‖ ^ 2 + M * ‖Y - Z‖ := by
  have hmono := semigroupHessian_gradient_sub hΨ hess (Y + W') (Z + W')
  rw [show Y + W' - (Z + W') = Y - Z by abel] at hmono
  have hK := mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg ‖Y - Z‖)
  have he : ⟪Y - Z, -(∇ Ψ (Z + W') - ∇ Ψ (Z + W))⟫_ℝ ≤ M * ‖Y - Z‖ := by
    rw [mul_comm M]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [norm_neg]; exact hb) (norm_nonneg _))
  have hh : -∇ Ψ (Y + W') - -∇ Ψ (Z + W) =
      -(∇ Ψ (Y + W') - ∇ Ψ (Z + W')) + -(∇ Ψ (Z + W') - ∇ Ψ (Z + W)) := by abel
  rw [hh, inner_add_right, inner_neg_right (Y - Z) (∇ Ψ (Y + W') - ∇ Ψ (Z + W'))]
  linarith only [hmono, hK, he]

/-- At each time the gradient diffusion path depends continuously on both its
initial state and its full continuous driver. -/
theorem continuous_gradientDiffusionPath_eval
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (T : ℝ≥0) :
    Continuous (fun p : E × C(ℝ≥0, E) => gradientDiffusionPath Ψ hΨ K hess p.1 p.2 T) := by
  apply continuous_iff_continuousAt.2
  intro p
  let I := Icc (0 : ℝ≥0) T
  let e (q : E × C(ℝ≥0, E)) := dist (q.2.restrict I) (p.2.restrict I)
  have hec : Continuous e :=
    ((ContinuousMap.continuous_restrict I).comp continuous_snd).dist continuous_const
  have he₀ : e p = 0 := dist_self _
  let X (q : E × C(ℝ≥0, E)) (s : ℝ) := gradientDiffusionPath Ψ hΨ K hess q.1 q.2 s.toNNReal
  let W (q : E × C(ℝ≥0, E)) (s : ℝ) := q.2 s.toNNReal - q.2 0
  have hXc (q : E × C(ℝ≥0, E)) : Continuous (X q) :=
    (gradientDiffusionPath Ψ hΨ K hess q.1 q.2).continuous.comp continuous_real_toNNReal
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := (T : ℝ))).bddAbove_image
    (hXc p).norm.continuousOn
  let B := closedBall (0 : E) (N + 2)
  have hΨ' := Energy.contDiff_gradient hΨ (m := 1) (by norm_num)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) (N + 2)).bddAbove_image
    (hΨ'.continuous_fderiv (by simp)).norm.continuousOn
  let L' : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith L' (∇ Ψ) B :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => hΨ'.differentiable (by simp) z)
      (fun z hz => NNReal.coe_le_coe.mp ((hL ⟨z, hz, rfl⟩).trans (le_max_left _ _)))
      (convex_closedBall _ _)
  let bound (q : E × C(ℝ≥0, E)) :=
    Real.sqrt (Real.exp ((2 * max K 0 + 1) * (T : ℝ)) *
      (‖q.1 - p.1‖ ^ 2 + (T : ℝ) * (2 * (L' : ℝ) * e q) ^ 2)) + 2 * e q
  have hbc : Continuous bound := by
    dsimp [bound]
    fun_prop
  have hb₀ : bound p = 0 := by simp [bound, he₀]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto bound (𝓝 p) (𝓝 0) := by
    rw [← hb₀]
    exact hbc.continuousAt
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  have hnear : ∀ᶠ q in 𝓝 p, e q < 1 := hec.continuousAt (Iio_mem_nhds (by rw [he₀]; norm_num))
  filter_upwards [hnear] with q hq
  have hW (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) : ‖W q s - W p s‖ ≤ 2 * e q := by
    have hs' : s.toNNReal ∈ I := ⟨zero_le, NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ hs.1]
      exact hs.2)⟩
    have hs₀ : (0 : ℝ≥0) ∈ I := ⟨le_rfl, zero_le⟩
    have h₁ := ContinuousMap.dist_apply_le_dist (f := q.2.restrict I) (g := p.2.restrict I) ⟨_, hs'⟩
    have h₂ := ContinuousMap.dist_apply_le_dist (f := q.2.restrict I) (g := p.2.restrict I) ⟨_, hs₀⟩
    simp only [ContinuousMap.restrict_apply, dist_eq_norm] at h₁ h₂
    change ‖q.2 s.toNNReal - q.2 0 - (p.2 s.toNNReal - p.2 0)‖ ≤ _
    rw [show q.2 s.toNNReal - q.2 0 - (p.2 s.toNNReal - p.2 0) =
      (q.2 s.toNNReal - p.2 s.toNNReal) - (q.2 0 - p.2 0) by abel]
    exact (norm_sub_le _ _).trans (by dsimp [e]; linarith only [h₁, h₂])
  let d (s : ℝ) := X q s - W q s - (X p s - W p s)
  have hd (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
      HasDerivWithinAt d (-∇ Ψ (X q s) - -∇ Ψ (X p s)) (Icc 0 (T : ℝ)) s :=
    (gradientDiffusionPath_sub_forcing_hasDerivWithinAt Ψ hΨ K hess q.1 q.2 hs).sub
      (gradientDiffusionPath_sub_forcing_hasDerivWithinAt Ψ hΨ K hess p.1 p.2 hs)
  have hE (s : ℝ) (hs : s ∈ Ioo 0 (T : ℝ)) :
      ⟪d s, -∇ Ψ (X q s) - -∇ Ψ (X p s)⟫_ℝ ≤
        max K 0 * ‖d s‖ ^ 2 + (2 * (L' : ℝ) * e q) * ‖d s‖ := by
    have hs' := Ioo_subset_Icc_self hs
    have h₁ : X p s ∈ B := by
      rw [mem_closedBall, dist_zero_right]
      exact (hN ⟨s, hs', rfl⟩).trans (le_add_of_nonneg_right (by norm_num))
    have h₂ : X p s + (W q s - W p s) ∈ B := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (by
        linarith only [hN ⟨s, hs', rfl⟩, hW s hs', hq])
    have hend : ‖∇ Ψ (X p s - W p s + W q s) - ∇ Ψ (X p s)‖ ≤ 2 * (L' : ℝ) * e q := by
      rw [show X p s - W p s + W q s = X p s + (W q s - W p s) by abel]
      have hh := hLip.dist_le_mul _ h₂ _ h₁
      simp only [dist_eq_norm, add_sub_cancel_left] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hW s hs') L'.2).trans_eq (by
        rw [mul_left_comm, mul_assoc (2 : ℝ)]
        rfl))
    have hh := semigroupPerturbed_gradient_drift hΨ hess (X q s - W q s) (X p s - W p s)
      (W p s) (W q s) (by simpa only [sub_add_cancel] using hend)
    simpa only [d, sub_add_cancel] using hh
  have hX₀ (q : E × C(ℝ≥0, E)) : X q 0 = q.1 := by
    change gradientDiffusionPath Ψ hΨ K hess q.1 q.2 (0 : ℝ).toNNReal = q.1
    rw [Real.toNNReal_zero, gradientDiffusionPath_apply]
    simp
  have hd₀ : d 0 = q.1 - p.1 := by
    simp only [d, W, Real.toNNReal_zero, sub_self, sub_zero, hX₀]
  have h := semigroupPerturbed_norm_sq T.2 (le_max_right K 0) hd hE
  rw [hd₀] at h
  have hT : (T : ℝ).toNNReal = T := Real.toNNReal_coe
  have heval (q : E × C(ℝ≥0, E)) :
      X q T = gradientDiffusionPath Ψ hΨ K hess q.1 q.2 T :=
    congrArg (gradientDiffusionPath Ψ hΨ K hess q.1 q.2) hT
  rw [← heval q, ← heval p]
  rw [dist_eq_norm, show X q T - X p T = d T + (W q T - W p T) by dsimp [d]; abel]
  exact (norm_add_le _ _).trans (add_le_add (Real.le_sqrt_of_sq_le h) (hW _ (right_mem_Icc.mpr T.2)))

end Phi44Eps.Proofs.Reversible.Flow
