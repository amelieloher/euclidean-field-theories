module

public import SigmaModel.Defs.Step.Restore

/-! Gathering an absolutely summable family by finite keys (L2066, L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical

/-- Gathering over finitely many keys keeps exactly the labels mapped to those keys. -/
theorem sum_gather_fibers {ι K : Type*} (S : Finset K) (key : ι → K) (f : ι → ℝ)
    (hf : Summable fun i => |f i|) :
    (∑ k ∈ S, ∑' i, if key i = k then f i else 0) =
      ∑' i, if key i ∈ S then f i else 0 := by
  have hs (k : K) : Summable (fun i => if key i = k then f i else 0) := by
    apply Summable.of_abs
    exact hf.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => by split <;> simp)
  rw [← Summable.tsum_finsetSum (fun k _ => hs k)]
  apply tsum_congr
  intro i
  simp

/-- The gathered central key reads the finite sum of all keys in its ball. -/
theorem gather_ball {n : ℕ} (F : TermFamily ℝ n Lattice) (M : ℕ) (Y : Lattice)
    (V : Config Lattice n) :
    F.gather Periods.plane M Y (Periods.plane.ball M Y)
        (Periods.plane.bondsIn (Periods.plane.ball M Y)) V =
      ∑ P ∈ (Periods.plane.ball M Y).powerset,
        ∑ E ∈ (Periods.plane.bondsIn (Periods.plane.ball M Y)).powerset, F Y P E V := by
  simp [TermFamily.gather]

end SigmaModel.ModelTaylorAux
