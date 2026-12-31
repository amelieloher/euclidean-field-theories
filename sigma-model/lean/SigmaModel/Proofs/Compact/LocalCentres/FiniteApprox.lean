module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Compactness.Compact

/-!
# Uniform finite approximation (for P2:L1082)

On a compact patch of spins a uniformly equicontinuous family of smooth
functions may be approximated by finitely many of its own members. This
allows uniform higher-derivative bounds while retaining the low-order
bounds and symmetries of the original family.
-/

public section

open Set

namespace SigmaModel.CompactLocalCentres

/-- A uniformly equicontinuous family with compact domain and range has a
finite uniform approximation by members of the family itself. -/
theorem finite_approx_family {X Y J : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (F : J → X → Y)
    (hF : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
      ∀ j x y, dist x y < d → dist (F j x) (F j y) < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset J, ∀ j, ∃ k ∈ S, ∀ x, dist (F j x) (F k x) < ε := by
  classical
  obtain ⟨d, hd, hmod⟩ := hF (ε / 3) (by positivity)
  obtain ⟨A, _, hAf, hAc⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ.totallyBounded : TotallyBounded (Set.univ : Set X)) d hd
  let : Fintype A := hAf.fintype
  let read (j : J) : A → Y := fun a => F j a.val
  have ht : TotallyBounded (Set.range read) :=
    isCompact_univ.totallyBounded.subset (Set.subset_univ _)
  obtain ⟨B, hBr, hBf, hBc⟩ :=
    Metric.finite_approx_of_totallyBounded ht (ε / 3) (by positivity)
  choose rep hrep using fun b : B => hBr b.property
  let : Fintype B := hBf.fintype
  let S : Finset J := Finset.univ.image rep
  refine ⟨S, fun j => ?_⟩
  obtain ⟨b, hb, hdist⟩ := by
    simpa only [Set.mem_iUnion, Metric.mem_ball] using hBc (Set.mem_range_self j)
  let k := rep ⟨b, hb⟩
  refine ⟨k, Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩, ?_⟩
  intro x
  obtain ⟨a, ha, hxa⟩ := by
    simpa only [Set.mem_iUnion, Metric.mem_ball] using hAc (Set.mem_univ x)
  have h1 := hmod j x a hxa
  have h2 := hmod k a x (by simpa only [dist_comm a x] using hxa)
  have h3 : dist (F j a) (F k a) < ε / 3 := by
    have hk : read k = b := hrep ⟨b, hb⟩
    have hd : dist (read j) (read k) < ε / 3 := hk.symm ▸ hdist
    exact (dist_le_pi_dist _ _ ⟨a, ha⟩).trans_lt hd
  calc
    _ ≤ dist (F j x) (F j a) + dist (F j a) (F k x) := dist_triangle _ _ _
    _ ≤ dist (F j x) (F j a) +
        (dist (F j a) (F k a) + dist (F k a) (F k x)) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε := by linarith

end SigmaModel.CompactLocalCentres
