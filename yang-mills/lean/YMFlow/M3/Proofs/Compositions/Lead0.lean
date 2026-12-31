module

public import YMFlow.M3.Proofs.Compositions.Cancel
import YMFlow.Lib.Gaussian.Gaussian04
import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08
import YMFlow.Lib.Taylor.Taylor22
import YMFlow.Lib.Taylor.Taylor37
import YMFlow.Lib.Torus.Torus05
import YMFlow.Lib.Torus.Torus09

/-!
# l.compositions, helper: lead kernels

The kernels `leadK Λ` with prescribed values `Λ_j(s,s')` in transport frames; differences of classes; the lead
kernels with a cutoff `φ` (`lamC`), and the class of a kernel from functions of the displacement with the bounds of
the class (`isClassO_of_fc`). With the cutoff `ψ` (supported in `|v| ≤ 3`) the lead is in every class.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

variable {N : ℕ} {S S' : Type}

/-! ## Differences of the classes -/

/-! ## Lead kernels -/

section Lead

variable {b : ℕ} {κ κ' : JSpace}

end Lead

/-! ## The data of the lead functions -/

/-! ## Lead kernels with a cutoff -/

section Cut

variable {b : ℕ} {κ κ' : JSpace}

theorem lamL_sub_lamC (b : ℕ) (κ κ' : JSpace)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) :
    Lib.Resolvent.lamL b κ κ' Fl R - Lib.Resolvent.lamC Lib.Resolvent.chi b κ κ' Fl R = Lib.Resolvent.lamC (fun v => Lib.Resolvent.psiB v) b κ κ' Fl R := by
  funext j s s'
  ext α β
  simp only [Lib.Resolvent.lamL, Lib.Resolvent.lamC, Lib.Resolvent.chi, Pi.sub_apply, Matrix.sub_apply, Matrix.of_apply]
  ring

end Cut

/-! ## The class from functions of the displacement -/

end YMFlow.M3.Proofs.Compositions
