module

public import YMFlow.Defs.Measure
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Torus.Torus11

/-!
# `W̃_m` is the torus sum of the normalized family `F.Wterm m`

(copied from M1 `Normal/WTorus`, `Normal/WFinal2`) For `m ≥ 1` the family of the admissible data has a
symmetric torus sum (part of `AdmissibleData.W_inv`), so `torusSum_normalize` applies; for `m = 0` the
canonical Wilson family has the torus sum `S_0 = data0.W.onTorus`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **`W̃_m = Σ_x Σ_Y a'_Y ∘ θ_x`** on the torus. -/
theorem Wt_eq_torusSum (F : Flow K) : ∀ (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)),
    F.Wt m hm U = torusSum (F.Wterm m hm) U
  | 0, hm, U => by
    obtain ⟨Bj, CW, hCW⟩ := Lib.OneStep.exists_canonLT (N := N) K.c K.c_pos
    have hT : ∀ V : Field (Torus (F.side 0)) (SU N), torusSum CW.a V = (F.adm 0 hm).W.onTorus V := by
      intro V
      rw [hCW, Lib.OneStep.torusSum_canon]
      exact (F.data0_W V).symm
    have hsym : SymInv (torusSum CW.a (L := F.side 0)) := by
      intro Θ V
      rw [hT, hT]
      exact (F.adm 0 hm).W_inv.2 Θ V
    show _ = torusSum (normalizeFamily canonicalWilsonTerm) U
    rw [← hCW, Lib.Torus.torusSum_normalize CW hsym U, hT, hT]
    rfl
  | m + 1, hm, U => by
    show _ = torusSum (normalizeFamily (F.data m hm).W.a) U
    rw [Lib.Torus.torusSum_normalize (F.data m hm).W (F.data m hm).W_inv.2 U]
    rfl

end YMFlow.M2.Proofs.Remainder
