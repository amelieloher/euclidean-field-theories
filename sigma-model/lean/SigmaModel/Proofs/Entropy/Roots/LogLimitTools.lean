module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Locally uniform limits of logarithms
P2:L5270–5279. On an open neighborhood where the limit takes values in the
slit plane, the local uniform convergence controls every Taylor coefficient.
-/

public section

namespace SigmaModel
namespace EntropyRootAnalysis

open Filter Set Metric
open scoped Topology

/-- Local uniform convergence of holomorphic functions propagates to
every iterated derivative. -/
theorem locallyUniform_iteratedDeriv {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {f : ι → ℂ → ℂ} {F : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn f F l U) (hU : IsOpen U)
    (hd : ∀ᶠ j in l, DifferentiableOn ℂ (f j) U) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun j => iteratedDeriv n (f j)) (iteratedDeriv n F) l U := by
  induction n generalizing f F with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    simp only [iteratedDeriv_succ']
    exact ih (h.deriv hd hU) (hd.mono fun j hj => hj.deriv hU)

/-- If the limiting holomorphic function is in the slit plane at a point,
the derivatives of the principal logarithms converge at that point. -/
theorem tendsto_iteratedDeriv_log {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    {f : ι → ℂ → ℂ} {F : ℂ → ℂ} (h : TendstoLocallyUniformlyOn f F l U)
    (hU : IsOpen U) (hd : ∀ᶠ j in l, DifferentiableOn ℂ (f j) U)
    {x : ℂ} (hx : x ∈ U) (hFx : F x ∈ Complex.slitPlane) (n : ℕ) :
    Tendsto (fun j => iteratedDeriv n (fun z => Complex.log (f j z)) x) l
      (𝓝 (iteratedDeriv n (fun z => Complex.log (F z)) x)) := by
  have hcont : ContinuousAt F x :=
    (h.continuousOn (hd.frequently.mono fun j hj => hj.continuousOn)).continuousAt
      (hU.mem_nhds hx)
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨d, hdpos, hdslit⟩ := Metric.isOpen_iff.mp Complex.isOpen_slitPlane (F x) hFx
  obtain ⟨e, hepos, heclose⟩ := Metric.continuousAt_iff.mp hcont (d / 3) (by positivity)
  let r := min R e / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith [min_le_left R e]
  have hre : r < e := by dsimp [r]; linarith [min_le_right R e]
  let B := closedBall x r
  let C := closedBall (F x) (2 * d / 3)
  have hBU : B ⊆ U := (closedBall_subset_ball hrR).trans hRU
  have hCs : C ⊆ Complex.slitPlane := (closedBall_subset_ball (by linarith)).trans hdslit
  have hFB (z : ℂ) (hz : z ∈ B) : dist (F z) (F x) < d / 3 :=
    heclose ((mem_closedBall.mp hz).trans_lt hre)
  have hconv : TendstoUniformlyOn f F l B :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp h B hBU (isCompact_closedBall _ _)
  have hfB : ∀ᶠ j in l, ∀ z ∈ B, f j z ∈ C := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv (d / 3) (by positivity)] with j hj z hz
    apply mem_closedBall.mpr
    have hdist := hj z hz
    have ht := dist_triangle (f j z) (F z) (F x)
    rw [dist_comm (F z) (f j z)] at hdist
    linarith [hFB z hz]
  have hFC : ∀ z ∈ B, F z ∈ C := fun z hz =>
    mem_closedBall.mpr (by linarith [hFB z hz])
  have hlog : UniformContinuousOn Complex.log C :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (fun z hz => (continuousAt_clog (hCs hz)).continuousWithinAt)
  have hlogconv := hlog.comp_tendstoUniformlyOn_eventually hfB hFC hconv
  have hdiff : ∀ᶠ j in l, DifferentiableOn ℂ (fun z => Complex.log (f j z)) (ball x r) := by
    filter_upwards [hd, hfB] with j hj hfj z hz
    have hzu : z ∈ U := hBU (ball_subset_closedBall hz)
    exact ((hj z hzu).differentiableAt (hU.mem_nhds hzu)).clog
      (hCs (hfj z (ball_subset_closedBall hz))) |>.differentiableWithinAt
  have hloc := hlogconv.tendstoLocallyUniformlyOn.mono (ball_subset_closedBall (x := x) (ε := r))
  exact (locallyUniform_iteratedDeriv hloc isOpen_ball hdiff n).tendsto_at
    (mem_ball_self hr)

end EntropyRootAnalysis
end SigmaModel
