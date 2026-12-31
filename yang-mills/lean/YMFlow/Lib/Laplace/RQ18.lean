module

public import YMFlow.Lib.Laplace.RQ16
public import YMFlow.Lib.Laplace.RQ11
public import YMFlow.Lib.Laplace.RQ17
public import YMFlow.Lib.Laplace.RQ1

/-!
# The critical point and the convexity of the phase on a torus

Where the cutoff is `1`, the phase is `y ↦ Φ(exp(ext y), exp B)`:
* at the coordinates of a critical field (`IsCriticalT`) its derivative in `y` vanishes (`CritPt`);
* its second derivative in `y` is at least `c_H` where the Hessian in exponential coordinates is (`Conv`).

Taken from `YMFlow.M3.Proofs.Reproduction.TCrit`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem phiT_eventually (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+) (θ : ContDiffBump (0 : Lie N))
    {y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (hy : ∀ f : FreeT K.b (K.fineSide Lc), ‖extL K.b (K.fineSide Lc) y f.1‖ < θ.rIn) (B : Field (Torus Lc) (Lie N)) :
    (fun y' => phiT K W0 Lc θ (y', B)) =ᶠ[𝓝 y]
      fun y' => YMFlow.Lib.Taylor.Fphi K W0 Lc (extL K.b (K.fineSide Lc) y', B) := by
  filter_upwards [prodCut_eventually_one θ hy] with y' hy'
  simp only [phiT, hy', one_mul]

theorem contDiffAt_Fphi_slice (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    {A : Field (Torus (K.fineSide Lc)) (Lie N)} (hA : ‖A‖ ≤ K.δ₀ / 4) (B : Field (Torus Lc) (Lie N)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A' => YMFlow.Lib.Taylor.Fphi K W0 Lc (A', B)) A :=
  (contDiffAt_Fphi H K W0 Lc (A, B) hA).comp A (contDiffAt_id.prodMk contDiffAt_const)

theorem pd1_phiT_eq (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    (θ : ContDiffBump (0 : Lie N)) (hθ : θ.rOut < K.δ₀ / 4)
    {y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (hy : ∀ f : FreeT K.b (K.fineSide Lc), ‖extL K.b (K.fineSide Lc) y f.1‖ < θ.rIn) (B : Field (Torus Lc) (Lie N)) :
    pd1 (phiT K W0 Lc θ) (y, B) =
      (fderiv ℝ (fun A => YMFlow.Lib.Taylor.Fphi K W0 Lc (A, B)) (extL K.b (K.fineSide Lc) y)).comp
        (extL K.b (K.fineSide Lc)) := by
  have h1 := hasFDerivAt_pd1 (contDiff_phiT H K W0 Lc θ hθ) B y
  have hn : ‖extL K.b (K.fineSide Lc) y‖ ≤ K.δ₀ / 4 :=
    norm_extL_lt (fun f => (hy f).trans (θ.rIn_lt_rOut.trans hθ)) (by have := K.δ₀_pos; positivity)
  have hF := ((contDiffAt_Fphi_slice H K W0 Lc hn B).differentiableAt (by simp)).hasFDerivAt
  have h2 := hF.comp y (extL K.b (K.fineSide Lc)).hasFDerivAt
  exact h1.unique (h2.congr_of_eventuallyEq (phiT_eventually K W0 Lc θ hy B))

/-- **The phase is critical at the coordinates of the critical field.** -/
theorem crit_phiT (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    (θ : ContDiffBump (0 : Lie N)) (hθ : θ.rOut < K.δ₀ / 4)
    {y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (hy : ∀ f : FreeT K.b (K.fineSide Lc), ‖extL K.b (K.fineSide Lc) y f.1‖ < θ.rIn)
    (hyr : ∀ e, ‖extL K.b (K.fineSide Lc) y e‖ < H.r) {r : ℝ} (B : Field (Torus Lc) (Lie N))
    (hU : IsCriticalT K W0 r (expField B) (expField (extL K.b (K.fineSide Lc) y))) :
    pd1 (phiT K W0 Lc θ) (y, B) = 0 := by
  rw [pd1_phiT_eq H K W0 Lc θ hθ hy B]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, zero_apply]
  have hn : ‖extL K.b (K.fineSide Lc) y‖ ≤ K.δ₀ / 4 :=
    norm_extL_lt (fun f => (hy f).trans (θ.rIn_lt_rOut.trans hθ)) (by have := K.δ₀_pos; positivity)
  have he : (fun A => YMFlow.Lib.Taylor.Fphi K W0 Lc (A, B)) =
      fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
        (fun U => torusPhi K W0 U (expField B)) (fun e => expSU (A e)) :=
    funext fun A => (YMFlow.Lib.Taylor.torusPhi_eq_Fphi K W0 Lc A B).symm
  have hd := (contDiffAt_Fphi_slice H K W0 Lc hn B).differentiableAt (by simp)
  rw [he] at hd ⊢
  refine fderiv_exp_eq_zero_of_crit H (fun U => torusPhi K W0 U (expField B)) _ hyr hd
    (Finset.univ.filter fun e => ¬ inTreeT K.b e) (fun e he X => ?_) _ (fun e he => ?_)
  · have hc := hU.2.2 e (Finset.mem_filter.1 he).2 X
    exact hc
  · have : inTreeT K.b e := by
      by_contra h; exact he (Finset.mem_filter.2 ⟨Finset.mem_univ e, h⟩)
    exact extL_tree v this

theorem pd2_phiT_eq (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    (θ : ContDiffBump (0 : Lie N)) (hθ : θ.rOut < K.δ₀ / 4)
    {y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (hy : ∀ f : FreeT K.b (K.fineSide Lc), ‖extL K.b (K.fineSide Lc) y f.1‖ < θ.rIn) (B : Field (Torus Lc) (Lie N)) :
    pd2 (phiT K W0 Lc θ) (y, B) =
      fderiv ℝ (fderiv ℝ fun y' => YMFlow.Lib.Taylor.Fphi K W0 Lc (extL K.b (K.fineSide Lc) y', B)) y := by
  have hφ := contDiff_phiT H K W0 Lc θ hθ
  have h1 : fderiv ℝ (fun y' => phiT K W0 Lc θ (y', B)) = fun y' => pd1 (phiT K W0 Lc θ) (y', B) :=
    funext fun y' => (hasFDerivAt_pd1 hφ B y').fderiv
  rw [← (hasFDerivAt_pd2 hφ B y).fderiv, ← h1]
  exact (phiT_eventually K W0 Lc θ hy B).fderiv.fderiv_eq

/-- **The phase is convex in `y` with constant `c_H`.** -/
theorem conv_phiT (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    (θ : ContDiffBump (0 : Lie N)) (hθ : θ.rOut < K.δ₀ / 4)
    {y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (hy : ∀ f : FreeT K.b (K.fineSide Lc), ‖extL K.b (K.fineSide Lc) y f.1‖ < θ.rIn) (B : Field (Torus Lc) (Lie N))
    {cH : ℝ} (hH : _root_.YMFlow.M2.HessGeT (hessExpT K W0 (expField B) (extL K.b (K.fineSide Lc) y)) cH)
    (v : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) :
    cH * ‖v‖ ^ 2 ≤ pd2 (phiT K W0 Lc θ) (y, B) v v := by
  have hn : ‖extL K.b (K.fineSide Lc) y‖ ≤ K.δ₀ / 4 :=
    norm_extL_lt (fun f => (hy f).trans (θ.rIn_lt_rOut.trans hθ)) (by have := K.δ₀_pos; positivity)
  have hFA := contDiffAt_Fphi_slice H K W0 Lc hn B
  have hF : ContDiffAt ℝ 2 (fun y' => YMFlow.Lib.Taylor.Fphi K W0 Lc (extL K.b (K.fineSide Lc) y', B)) y :=
    (hFA.comp y (extL K.b (K.fineSide Lc)).contDiff.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
  have he : (fun A => torusPhi K W0 (expField A) (expField B)) =
      fun A => YMFlow.Lib.Taylor.Fphi K W0 Lc (A, B) :=
    funext fun A => YMFlow.Lib.Taylor.torusPhi_eq_Fphi K W0 Lc A B
  have hF' : ContDiffAt ℝ 2 (fun A => torusPhi K W0 (expField A) (expField B)) (extL K.b (K.fineSide Lc) y) := by
    rw [he]; exact hFA.of_le (WithTop.coe_le_coe.2 le_top)
  have h := hess_line_ge K W0 (expField B) _ hF' hH v
  rw [pd2_phiT_eq H K W0 Lc θ hθ hy B, ← iteratedDeriv_two_line _ y hF v]
  have hl : (fun t : ℝ => YMFlow.Lib.Taylor.Fphi K W0 Lc (extL K.b (K.fineSide Lc) (y + t • v), B)) =
      fun t => torusPhi K W0 (expField (extL K.b (K.fineSide Lc) y + t • extL K.b (K.fineSide Lc) v))
        (expField B) := by
    funext t; rw [map_add, map_smul, YMFlow.Lib.Taylor.torusPhi_eq_Fphi]
  rw [hl]
  exact h

end YMFlow.Lib.Laplace
