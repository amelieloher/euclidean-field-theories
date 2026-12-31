module

public import YMFlow.Paper.Defs.S13Cube
public import YMFlow.M1.Defs.Gauge

/-!
# YMFlow.Lib.LatticeSym.XR1

Library subject `LatticeSym`: declarations with the same type in two M4–M6 proofs, copied here
unchanged except for their namespace. Source:

- `YMFlow.M456.Proofs.QuadTransfer` (`Steps.lean`: `length_rootSteps_le`; `Phi.lean`: `sum_natAbs_le`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open YMFlow

theorem length_rootSteps_le : ∀ (f : ℕ) (y : Pt ℤ) (i : Dir), (rootSteps f y i).length ≤ f := by
  intro f
  induction f with
  | zero => intro y i; simp [rootSteps]
  | succ f ih =>
    intro y i
    simp only [rootSteps]
    split
    · simp
    · split_ifs
      · simpa using ih _ _
      · simpa using ih _ _
      · simp

theorem sum_natAbs_le {R : ℕ} {e : Link ℤ} (he : InBox R e) : ∑ k, (e.1 k).natAbs ≤ 4 * R := by
  have h : ∀ k, (e.1 k).natAbs ≤ R := fun k => by
    have := he.1 k
    simp only [Pi.zero_apply, sub_zero] at this
    rw [abs_le] at this
    omega
  calc ∑ k, (e.1 k).natAbs ≤ ∑ _k : Dir, R := Finset.sum_le_sum fun k _ => h k
    _ = 4 * R := by simp

end YMFlow.Lib.LatticeSym
