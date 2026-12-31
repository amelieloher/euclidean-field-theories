module

public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# Lift: distances on `ℤ⁴` and summability of exponentials (helper of Lift)

The triangle inequality for `pdist`, its behaviour under the scaling `coarseZ`, and the summability
of `e ↦ exp(-a |e - y|)` over the links of `ℤ⁴`, with the value of the sum independent of `y`.
-/

public section

namespace YMFlow.M1.Lift

open YMFlow

theorem pdist_coarseZ_le (n : ℕ) (u v : Pt ℤ) :
    pdist (coarseZ n u) (coarseZ n v) ≤ n * pdist u v := by
  rw [Lib.LatticeSym.pdist_le_iff]
  intro k
  have h := Lib.LatticeSym.natAbs_le_pdist u v k
  simp only [coarseZ]
  rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ h

theorem coarseZ_pow_succ (b j : ℕ) (x : Pt ℤ) :
    coarseZ (b ^ (j + 1)) x = coarseZ (b ^ j) (coarseZ b x) := by
  funext i
  simp only [coarseZ]
  push_cast
  ring

end YMFlow.M1.Lift
