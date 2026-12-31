module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Hurwitz's theorem for entire functions

`entire_limit_ne_zero`: a locally uniform limit of entire functions without zeros in an open set `U` has no zeros in `U`, if it is not identically zero. The proof
applies the maximum principle to the reciprocals. It is used for `Phi44Eps.LeeYangZeros.Stmt` when some of the numbers `f(x)` vanish.

Ported from the formalization of the four-dimensional model, `archive/v1/Phi44/LeeYang/HolomorphicLimit.lean`.
-/

public section

open Filter Set Metric
open scoped Topology

namespace Phi44Eps.Proofs.LeeYang

private theorem lower_at_center {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {x : ℂ} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hnz : ∀ y ∈ closedBall x r, F y ≠ 0)
    (hb : ∀ y ∈ sphere x r, m ≤ ‖F y‖) : m ≤ ‖F x‖ := by
  have hc : closure (ball x r) = closedBall x r := closure_ball x hr.ne'
  have hi : DiffContOnCl ℂ (fun y => (F y)⁻¹) (ball x r) :=
    hF.diffContOnCl.inv (fun y hy => hnz y (hc ▸ hy))
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hi
    (C := m⁻¹) (fun y hy => ?_) (subset_closure (mem_ball_self hr))
  · rw [norm_inv] at hh
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hnz x (mem_closedBall_self hr.le))) hm).mp hh
  rw [frontier_ball x hr.ne'] at hy
  rw [norm_inv]
  exact (inv_le_inv₀ (hm.trans_le (hb y hy)) hm).mpr (hb y hy)

/-- Hurwitz nonvanishing for an entire limit on an open domain, given a point
where the limit is nonzero. -/
theorem entire_limit_ne_zero {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ n, Differentiable ℂ (F n)) (hf : Differentiable ℂ f)
    (hlim : TendstoLocallyUniformly F f l)
    (hnz : ∀ᶠ n in l, ∀ y ∈ U, F n y ≠ 0) {a : ℂ} (ha : f a ≠ 0)
    {x : ℂ} (hx : x ∈ U) : f x ≠ 0 := by
  have hana : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hiso : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
    rcases (hana x (mem_univ x)).eventually_eq_zero_or_eventually_ne_zero with he | he
    · exact (ha (hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ x) he (mem_univ a))).elim
    · exact he
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨δ, hδ, hδnz⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  let r := min R δ / 2
  have hr : 0 < r := half_pos (lt_min hR hδ)
  have hrR : r < R := (half_lt_self (lt_min hR hδ)).trans_le (min_le_left _ _)
  have hrδ : r < δ := (half_lt_self (lt_min hR hδ)).trans_le (min_le_right _ _)
  have hclosed : closedBall x r ⊆ U := (closedBall_subset_ball hrR).trans hsub
  have hsp y (hy : y ∈ sphere x r) : f y ≠ 0 := by
    have hd := mem_sphere.mp hy
    refine hδnz (hd.trans_lt hrδ) ?_
    exact mem_compl_singleton_iff.mpr (dist_pos.mp (hd ▸ hr))
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hf.continuous.norm.continuousOn
  have hm : 0 < ‖f y‖ / 2 := half_pos (norm_pos_iff.mpr (hsp y hy))
  have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim)
    (sphere x r) (isCompact_sphere _ _)
  have hb : ∀ᶠ n in l, ‖f y‖ / 2 ≤ ‖F n x‖ := by
    filter_upwards [hnz, Metric.tendstoUniformlyOn_iff.mp hunif _ hm] with n hn hnear
    refine lower_at_center (hF n) hr hm (fun z hz => hn z (hclosed hz)) fun z hz => ?_
    have h₁ : ‖f y‖ ≤ ‖f z‖ := hmin hz
    have h₂ := norm_le_insert' (f z) (F n z)
    have h₃ := hnear z hz
    rw [dist_eq_norm] at h₃
    linarith only [h₁, h₂, h₃]
  have hpt := hlim.tendstoLocallyUniformlyOn (s := univ) |>.tendsto_at (mem_univ x)
  exact norm_pos_iff.mp (hm.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hpt.norm hb))

end Phi44Eps.Proofs.LeeYang
