module

public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import YMFlow.Lib.Torus.Torus06
public import YMFlow.M2.Statements.Flow
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Gaussian.Gaussian08
import YMFlow.Lib.SUChart.SUChart06

/-!
# x.gaugeobs (08:32-40)

For `N ≥ 2` the two parts are `partLocal` (`GaugeDiff/Cover.lean`) and `partObs`
(`GaugeDiff/Obs.lean`), from the facts on `SU(N)` collected in `SUUsed` (`GaugeDiff/Curve.lean`).
For `N < 2` the Lie algebra is `0`, every form of positive degree vanishes and both parts are trivial.
-/

public section

namespace YMFlow.M2.Proofs.GaugeDiff

variable {N : ℕ}

/-- A multilinear map of a positive number of arguments in `0` vanishes. -/
private theorem cml_eq_zero (hN : N < 2) {l : ℕ} (hl : 1 ≤ l)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (v : Fin l → Lie N) : M v = 0 := by
  haveI := Lib.SUChart.subsingleton_lie hN
  haveI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  rw [Subsingleton.elim v 0]
  exact M.map_zero

/-- For `N < 2` every family of forms is gauge invariant up to every order `n ≥ 1`. -/
private theorem gaugeInvUpTo_of_lt (hN : N < 2) {n : ℕ} (hn : 1 ≤ n) (F : (l : ℕ) → Form N l) :
    GaugeInvUpTo n F := by
  refine ⟨hn, fun l hl _ σ es X => by rw [cml_eq_zero hN hl, cml_eq_zero hN hl], fun A φ u _ => ?_⟩
  have e : (fun z : ℝ => ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
      ((F l).evalOn (gaugeSupp A φ) (gaugeLie (z • ⇑A) (z • ⇑φ)) -
        (F l).evalOn (gaugeSupp A φ) (z • ⇑A))) = fun _ => 0 := by
    funext z
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl1 := (Finset.mem_Icc.1 hl).1
    simp [Form.evalOn, cml_eq_zero hN hl1]
  rw [e]
  simp [taylorCoeff]

/-- **x.gaugeobs** (08:32-40). -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.M2.GaugeDiff.Stmt N := by
  intro N hSU
  by_cases hN : 2 ≤ N
  · obtain ⟨c₁, h⟩ := Lib.Gaussian.exists_suUsed hSU hN
    exact ⟨Lib.Gaussian.partLocal h (by omega), Lib.Gaussian.partObs h (by omega)⟩
  · have hN' : N < 2 := by omega
    refine ⟨fun c Cj W n hn => gaugeInvUpTo_of_lt hN' hn _, fun n hn F F' _ _ _ A i φ => ?_⟩
    refine Finset.sum_eq_zero fun es _ => ?_
    exact cml_eq_zero hN' hn _ _

end YMFlow.M2.Proofs.GaugeDiff
