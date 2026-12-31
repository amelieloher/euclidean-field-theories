module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Lib.Misc.Misc09

/-!
# YMFlow.Lib.Torus.RJ1

Library subject `Torus`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.KmAll.Pre`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

theorem transInvMat_herm {Y : Matrix Dir Dir ℂ} (hH : Y.IsHermitian) (h : Dir → ℂ) :
    (transInvMat Y h)ᴴ = transInvMat Y h := by
  unfold transInvMat
  split_ifs
  · simp
  · rw [conjTranspose_sub, conjTranspose_nonsing_inv, conjTranspose_add, hH.eq, YMFlow.Lib.Misc.projOf_herm]

end YMFlow.Lib.Torus
