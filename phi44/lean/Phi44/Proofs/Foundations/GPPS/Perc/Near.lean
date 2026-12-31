module

public import Phi44.Proofs.Foundations.GPPS.Perc.Events
import all Phi44.Proofs.Foundations.GPPS.Cluster.Surgery
import Phi44.Proofs.Foundations.GPPS.Cluster.Boxes
import Phi44.Proofs.Foundations.GPPS.Cluster.InsertionLaw
import Phi44.Proofs.Foundations.GPPS.Limit.Box
import Phi44.Proofs.Foundations.GPPS.Limit.Incident

/-! # Positive mixed connectivity at a prescribed pair of sites -/

open Filter MeasureTheory Set

namespace Phi44.Proofs.GPPSPerc

open Phi44.GPPS Phi44.Proofs.GPPSCluster Phi44.Proofs.GPPSLimit

/-- Complete tanglings and double-bond insertion inside a lattice box
give positive connection probability for fixed sites. -/
public theorem connection_pos (h1 : GPPSCurrentExpansion.Stmt)
    (h3 : GPPSPositivityOfTanglings.Stmt) {g lam : ℝ} (hg : 0 < g)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure ClusterPair}
    (hP : IsMixedCurrentLimit g lam ρ P) (hmeas : current_events_measurable)
    (hSupport : ∀ᵐ q ∂P, HasLatticeSupport q) (x y : Site) :
    0 < P (connection x y) := by
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨r, hr⟩ := ((eventually_mem_box x).and ((eventually_mem_box y).and
    ((eventually_mem_box (x + unitVec 0)).and (eventually_mem_box (y + unitVec 0))))).exists
  obtain ⟨hx, hy, hx', hy'⟩ := hr
  let A : Set ClusterPair := {q | HasLatticeSupport q}
  have hA : 0 < P A := by
    have he : A =ᵐ[P] univ := ae_eq_univ.mpr hSupport
    rw [measure_congr he, measure_univ]
    exact zero_lt_one
  refine positive_completeInsertion h1 h3 hg hρ hP (box r)
    (measurable_connection hmeas x y) hA ?_
  intro n m q hq hcounts
  obtain ⟨p, _, hp⟩ := inserted_step hcounts hx hx' ((mem_latticeNeighbours _ _).mpr ⟨0, Or.inl rfl⟩)
  obtain ⟨t, _, ht⟩ := inserted_step hcounts hy hy' ((mem_latticeNeighbours _ _).mpr ⟨0, Or.inl rfl⟩)
  exact ⟨p, t, connected_of_connectedIn
    (insertion_lift_connected hq (box_latticeConnected r) hcounts
      (connectedIn_refl hp.1 hx) (connectedIn_refl ht.1 hy))⟩

end Phi44.Proofs.GPPSPerc
