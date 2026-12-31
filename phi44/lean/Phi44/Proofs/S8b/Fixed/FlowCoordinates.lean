module

public import Phi44.Defs.S8b.BareDerivative

/-!
# Local coordinate uniqueness in the fixed-level comparison

At a fixed level the energy depends on the bare mass, and the coordinate
equations depend on the scheduled mass at that level (line 2409). Uniqueness
on a neighbourhood thus gives equality of the coordinate derivatives there.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Fixed

/-- Two local coordinate families agree at level `i` whenever their
scheduled masses at that level agree and there is a neighbourhood of
unique coordinates for the first schedule. -/
public theorem flowCoords_eventually_eq_at_level
    {b Q M i n n' : ℕ} [NeZero b] [NeZero Q]
    {θ g l : ℝ} {S S' U : Set ℝ} {t t' : ℕ → ℝ}
    {ν r gm ν' r' gm' : ℕ → ℝ → ℝ}
    (hi : i ≤ n) (hi' : i ≤ n') (ht : t i = t' i)
    (hS : S ∈ 𝓝 l) (hS' : S' ∈ 𝓝 l) (hU : U ∈ 𝓝 l)
    (h : UniqueFlowCoords b Q M θ g t n U)
    (hc : IsFlowCoords b Q M θ g t n S ν r gm)
    (hc' : IsFlowCoords b Q M θ g t' n' S' ν' r' gm') :
    (fun u => (ν i u, r i u, gm i u)) =ᶠ[𝓝 l] (fun u => (ν' i u, r' i u, gm' i u)) := by
  filter_upwards [hS, hS', hU] with u hu hu' huU
  have hc'u := hc' i hi' u hu'
  rw [← ht] at hc'u
  exact (h i hi u huU).unique (hc i hi u hu) hc'u

/-- Equality of local coordinate triples gives equality of the terms in
the fixed-level estimate at identical values of the two masses. -/
public theorem fixed_flow_distance_eq_zero
    {b i : ℕ} {l : ℝ} {ν r gm ν' r' gm' : ℕ → ℝ → ℝ}
    (h : (fun u => (ν i u, r i u, gm i u)) =ᶠ[𝓝 l] (fun u => (ν' i u, r' i u, gm' i u))) :
    |ν i l - ν' i l| + |gm i l - gm' i l| +
      |zCoord b i (ν i) (r i) l - zCoord b i (ν' i) (r' i) l| = 0 := by
  have hz : zCoord b i (ν i) (r i) l = zCoord b i (ν' i) (r' i) l := by
    have hprod : (fun u => ν i u * r i u) =ᶠ[𝓝 l] (fun u => ν' i u * r' i u) :=
      h.mono fun u hu => congrArg (fun p : ℝ × ℝ × ℝ => p.1 * p.2.1) hu
    unfold zCoord
    rw [hprod.deriv_eq]
  have hν := congrArg Prod.fst h.self_of_nhds
  have hg := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h.self_of_nhds
  change ν i l = ν' i l at hν
  change gm i l = gm' i l at hg
  rw [hν, hg, hz, sub_self, sub_self, sub_self, abs_zero, add_zero, add_zero]

end Phi44.Proofs.Fixed
