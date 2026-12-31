module

public import YMFlow.M1.Statements.Volume

/-!
# YMFlow.Lib.LatticeSym.RJ1

Library subject `LatticeSym`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.MainM1`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open MeasureTheory ProbabilityTheory Filter Topology
variable {N : ℕ} {ε : ℝ}

theorem Y0_slab {h : ℕ} {e : Link ℤ} (he : e ∈ CondExp.Y0 h) :
    |e.1 3| ≤ (h : ℤ) ∧ |e.tgt 3| ≤ (h : ℤ) := by
  simp only [CondExp.Y0, Finset.mem_filter, ballLinks, Finset.mem_product,
    Fintype.mem_piFinset, Finset.mem_Icc] at he
  obtain ⟨⟨h1, -⟩, h2⟩ := he
  refine ⟨abs_le.mpr (h1 3), ?_⟩
  have h3 : CoordAbs.cabs (e.tgt 3 - (0 : Pt ℤ) 3) ≤ h :=
    le_trans (Finset.le_sup (f := fun i => CoordAbs.cabs (e.tgt i - (0 : Pt ℤ) i))
      (Finset.mem_univ 3)) h2
  change (e.tgt 3 - 0).natAbs ≤ h at h3
  rw [sub_zero] at h3
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

end YMFlow.Lib.LatticeSym
