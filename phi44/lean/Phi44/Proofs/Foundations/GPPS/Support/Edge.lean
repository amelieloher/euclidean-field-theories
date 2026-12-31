module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Edge deletion for a finite Ising current

Removing one traversal of a bond toggles the parities at its two ends.
Its factorial weight incurs at most one factor of the bond coupling,
as in GPPS Lemma 4.7, p. 44.
-/

open scoped ENNReal NNReal symmDiff

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem degree_add {V : Type} (n m : Current V) (v : V) :
    degree (n + m) v = degree n v + degree m v := by
  classical
  unfold degree
  apply Finsupp.sum_add_index'
  · intro e
    simp
  · intro e a b
    split <;> simp_all

end Phi44.Proofs.GPPSSupport
