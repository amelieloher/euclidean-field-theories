module

public import YMFlow.M2.Proofs.Vertices.PerNorm2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M2.Statements.Heat
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Lib.Torus.Torus10
import YMFlow.Lib.Torus.Torus12
import YMFlow.Lib.Torus.Torus14

/-!
# Vertices: the norm of the torus seeds (`PartTorusNorm`)

`seedT = P_L seedZ` (`PartPer`), the norm of a periodic kernel is at most the norm on `ℤ⁴` (`r ≥ 0`), and `PartNorm`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Vertices

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

theorem partTorusNorm (K : Construction N ε) : M2.Vertices.PartTorusNorm K := by
  intro r j d hr hj
  obtain ⟨C, hC⟩ := Lib.Torus.partNorm K r j d hj
  refine ⟨C, fun H q G Lc Lf hD => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Lib.Torus.kernANorm_zero_deg]; exact zero_le
  · have hP := Lib.Torus.partPer K H q j G Lc Lf hD j d hj le_rfl hd
    rw [hP.2.2]
    exact (kernANorm_perMK K hD.1 hd r hr _ hP.1).trans (hC H q G)

end YMFlow.M2.Proofs.Vertices
