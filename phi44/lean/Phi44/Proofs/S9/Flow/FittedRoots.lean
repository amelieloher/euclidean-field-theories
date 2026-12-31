module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith

/-!
# Convergence of the fitted stiffness roots

The uniqueness argument of `p.flow` at `paper/phi44.tex` line 2956
uses the lower slope bound and pointwise convergence of the fitted functions.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- A common positive lower slope bound prevents two separated limit points of the
roots, even when the pointwise limit of the fitted functions is discontinuous. -/
public theorem criticalFlow_tendsto_fittedRoots {a b d : ℝ} (hd : 0 < d)
    {r : ℕ → ℝ} {F : ℕ → ℝ → ℝ} (hr : ∀ᶠ n in atTop, r n ∈ Set.Icc a b)
    (hzero : ∀ᶠ n in atTop, F n (r n) = 0)
    (hslope : ∀ᶠ n in atTop, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      d * (y - x) ≤ F n y - F n x)
    (hpoint : ∀ x ∈ Set.Icc a b, ∃ z, Tendsto (fun n => F n x) atTop (𝓝 z)) :
    ∃ c ∈ Set.Icc a b, Tendsto r atTop (𝓝 c) := by
  obtain ⟨c, hc, hcluster⟩ := isCompact_Icc.exists_mapClusterPt (tendsto_principal.mpr hr)
  refine ⟨c, hc, isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hr ?_⟩
  have hcunique (s t : ℝ) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
      (hs' : MapClusterPt s atTop r) (ht' : MapClusterPt t atTop r) : ¬ s < t := by
    intro hst
    let x := (s + t) / 2
    have hsx : s < x := by dsimp only [x]; linarith
    have hxt : x < t := by dsimp only [x]; linarith
    have hx : x ∈ Set.Icc a b := ⟨hs.1.trans hsx.le, hxt.le.trans ht.2⟩
    obtain ⟨z, hz⟩ := hpoint x hx
    obtain ⟨φ, hφ, hφs⟩ := hs'.tendsto_subseq
    obtain ⟨ψ, hψ, hψt⟩ := ht'.tendsto_subseq
    have hφlim := hφ.tendsto_atTop
    have hψlim := hψ.tendsto_atTop
    have hpos : d * (x - s) ≤ z := by
      apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hφs).const_mul d) (hz.comp hφlim)
      filter_upwards [hφlim.eventually hr, hφlim.eventually hzero, hφlim.eventually hslope,
        hφs.eventually_lt_const hsx] with n hn hzn hsn hxn
      simpa only [Function.comp_apply, hzn, sub_zero] using hsn (r (φ n)) hn x hx hxn.le
    have hneg : z ≤ -(d * (t - x)) := by
      apply le_of_tendsto_of_tendsto (hz.comp hψlim) ((((hψt.sub tendsto_const_nhds).const_mul d).neg))
      filter_upwards [hψlim.eventually hr, hψlim.eventually hzero, hψlim.eventually hslope,
        hψt.eventually_const_lt hxt] with n hn hzn hsn hxn
      have hh := hsn x hx (r (ψ n)) hn hxn.le
      rw [hzn, zero_sub] at hh
      exact le_neg_of_le_neg hh
    have hp : 0 < d * (x - s) := mul_pos hd (sub_pos.mpr hsx)
    have hq : 0 < d * (t - x) := mul_pos hd (sub_pos.mpr hxt)
    linarith only [hpos, hneg, hp, hq]
  intro y hy hy'
  exact le_antisymm (le_of_not_gt (hcunique c y hc hy hcluster hy'))
    (le_of_not_gt (hcunique y c hy hc hy' hcluster))

/-- The derivative output of the fitted equation supplies the lower slope bound. -/
public theorem criticalFlow_fittedSlope {a b d : ℝ} {F F' : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (F' x) (Set.Icc a b) x ∧ d ≤ F' x) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → d * (y - x) ≤ F y - F x := by
  have hd (x : ℝ) (hx : x ∈ interior (Set.Icc a b)) : HasDerivAt F (F' x) x :=
    (h x (interior_subset hx)).1.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (h x hx).1.continuousWithinAt)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.symm ▸ (h x (interior_subset hx)).2)

end Phi44.Proofs
