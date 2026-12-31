module

public import YMFlow.M1.Proofs.Km.Induct
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Defs.Aliases
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Taylor.Taylor20
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus13

/-!
# Statement 4.4 for the forms `K_m`, periodicity of the symbols (helper of Km)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Km

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem transInv_add_int (K : Kern) (k : Dir → ℝ) (n : Pt ℤ) : K.transInv (k + Lib.Misc.shv n) = K.transInv k := by
  unfold Kern.transInv
  rw [Lib.Taylor.symbolK_add_int]
  have : hvec (k + Lib.Misc.shv n) = hvec k := Lib.Taylor.hvec_add_int k n
  rw [this]

/-- The consequences of Statement 4.4 used below, at one momentum. -/
def LegAt (K : Kern) (k : Dir → ℝ) : Prop :=
  K.symbolK k *ᵥ hvec k = 0 ∧ K.transInv k *ᵥ hvec k = 0 ∧
    K.transInv k * K.symbolK k = piK k ∧ K.symbolK k * K.transInv k = piK k ∧
    0 ≤ K.transInv k ∧ (K.symbolK k).IsHermitian ∧ (K.symbolK k).PosSemidef

theorem legAt_all {N : ℕ} {ε : ℝ} (K : Construction N ε) (hL : Legendre.Stmt)
    (hF : Fluctuation.Stmt N ε K) (m : ℕ) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    LegAt (Kseq K.params m) k := by
  obtain ⟨η, ν, hη, hη1, hν, hK⟩ := class_all K hF m
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := (hL η hη _ (Lib.Misc.legHyp hη hν hK)).1 k hk hk0
  have hH := Lib.Torus.symbolK_herm hK.1 hK.2.1 k
  refine ⟨h1, h2, h3, h4, h5, hH, ?_⟩
  exact Lib.Torus.psd_of_qf hH (Lib.Torus.psd_of_inv hH h1 h5 h3)

end YMFlow.M1.Km
