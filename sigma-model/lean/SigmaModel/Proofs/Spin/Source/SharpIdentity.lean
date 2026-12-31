module

public import SigmaModel.Proofs.Spin.Source.SharpRows

/-!
# Restored-row evaluation on the lifted window
L3491–L3494. The literal cutoff row is the truncated planar sum plus
the mass restored at the actual centre.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus

/-- Evaluate the cutoff row as a planar finite sum and the restored mass. -/
theorem sharp_sum_restored {E : Type} [AddCommMonoid E] [Module ℝ E]
    {S : Finset Lattice} (o : S) (r : ℝ) (p : Lattice → ℝ) (f : Lattice → E) :
    let T := S.filter fun y => euclNorm (y - o.1) ≤ r / 10
    (∑ y : S, spinSharp o r p y • f y.1) =
      (∑ y ∈ T, p y • f y) + ((∑' y, p y) - ∑ y ∈ T, p y) • f o.1 := by
  classical
  intro T
  unfold spinSharp
  simp_rw [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hp : (∑ z : S, if euclNorm (z.1 - o.1) ≤ r / 10 then p z.1 else 0) =
      ∑ z ∈ T, p z := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl)
      (fun z => if euclNorm (z - o.1) ≤ r / 10 then p z else 0)]
    rw [← Finset.sum_filter]
  have hf : (∑ y : S, if euclNorm (y.1 - o.1) ≤ r / 10 then p y.1 • f y.1 else 0) =
      ∑ y ∈ T, p y • f y := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl)
      (fun y => if euclNorm (y - o.1) ≤ r / 10 then p y • f y else 0)]
    rw [← Finset.sum_filter]
  rw [hp, hf]

/-- A lattice point omitted by the sharp row is at least the cutoff distance away,
even when it lies outside the original lifted square. -/
theorem sharp_omitted_distance {o : Lattice} {r : ℕ}
    (x : spinWindow o r) (hx : x.1 = o) :
    ∀ y ∉ (spinWindow o r).filter (fun y => euclNorm (y - x.1) ≤ (r : ℝ) / 10),
      (r : ℝ) / 10 ≤ euclNorm (y - o) := by
  classical
  intro y hy
  rw [hx] at hy
  by_contra h
  have hle : euclNorm (y - o) < (r : ℝ) / 10 := lt_of_not_ge h
  apply hy
  refine Finset.mem_filter.mpr ⟨?_, hle.le⟩
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hcoord := coord_abs_le (y - o) i
  rw [Pi.sub_apply, Int.cast_sub] at hcoord
  have hR : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have habs : |(y i : ℝ) - o i| ≤ r := by linarith
  obtain ⟨hlo,hhi⟩ := abs_le.mp habs
  exact ⟨by exact_mod_cast (show (o i : ℝ) - r ≤ y i by linarith),
    by exact_mod_cast (show (y i : ℝ) ≤ o i + r by linarith)⟩

end SigmaModel.SpinSource
