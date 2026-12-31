module

public import KPZ.Defs.Plane
import KPZ.Proofs.Sec09a.LocalTest.TorusPacking
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice

/-! Separation of torus neighborhoods. -/

open Metric Set
open scoped ENNReal

namespace KPZ

public theorem disjoint_torus_neighborhoods {l : ℝ≥0∞} {z : Plane} {d ρ t : ℝ}
    (h : 2 * (ρ + d / 8) < torusNorm l z) :
    Disjoint {p : ℝ × Plane | p.1 ∈ Icc 0 t ∧ torusNorm l (p.2 - 0) ≤ ρ + d / 8}
      {p : ℝ × Plane | p.1 ∈ Icc 0 t ∧ torusNorm l (p.2 - z) ≤ ρ + d / 8} := by
  refine Set.disjoint_left.2 fun p hp hq => ?_
  have h₁ : torusNorm l p.2 ≤ ρ + d / 8 := by simpa only [sub_zero] using hp.2
  have h₂ : torusNorm l (z - p.2) ≤ ρ + d / 8 := by
    rw [← neg_sub, resolvent_torusNorm_neg]
    exact hq.2
  have hh := LocalTest.local_torusNorm_add_le l p.2 (z - p.2)
  rw [show p.2 + (z - p.2) = z by abel] at hh
  linarith only [h, h₁, h₂, hh]

public theorem torusNorm_one_le_one (x : Plane) : torusNorm 1 x ≤ 1 := by
  let β := torusRep 1 x - x
  have hβ : -β ∈ lattice 1 :=
    WeightAux.neg_mem_lattice (WeightAux.torusRep_sub_mem 1 x)
  have he : x - (-β) = torusRep 1 x := by dsimp [β]; abel
  refine (infDist_le_dist_of_mem hβ).trans ?_
  rw [dist_eq_norm, he]
  simpa only [ENNReal.toReal_one] using Foundations.Tools.norm_torusRep_le
    (by norm_num : (0 : ℝ≥0∞) < 1) ENNReal.one_lt_top x

end KPZ
