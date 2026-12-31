module

public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import YMFlow.M1.Defs.Forms
public import YMFlow.M1.Defs.GaussPoly
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.ENNReal.Real
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.Defs.Group
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Poly.Poly01

public section

namespace YMFlow.M1.PolyLocal

open YMFlow

/-- Statement 8.2 (local polynomials), note:1767-1778. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.PolyLocal.Stmt N ε K := by
  intro N ε K ν hν d F m hm c₁ hc χ₀ hχ D S hcube hdist X hXtree hinj P hP hPX
  have hb : K.b ∣ (F.side m : ℕ) := ⟨_, F.side_succ hm⟩
  refine ⟨⟨⟨0, Finset.mem_singleton_self _⟩, by simp, fun y hy => ?_⟩, fun e he => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hy
    subst hy
    exact ⟨hcube, hdist⟩
  · rw [Lib.Graphs.inTreeT_projLink_iff hb]
    exact hXtree e he
  · refine ⟨?_, ?_, fun A B hA => ?_⟩
    · exact Lib.Poly.isLocalAt_bound hν (F.side_succ hm) P X hP hPX
    · exact (MvPolynomial.totalDegree_smul_le _ _).trans (Lib.Poly.totalDegree_toLocal_le P X)
    · rw [localEval, MvPolynomial.smul_eval, ← localEval, Lib.Poly.localEval_eq P X hPX A B hA]

end YMFlow.M1.PolyLocal
