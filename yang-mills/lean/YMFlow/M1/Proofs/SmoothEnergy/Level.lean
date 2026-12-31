module

public import YMFlow.M1.Proofs.SmoothEnergy.Basic
public import YMFlow.M1.Proofs.SmoothEnergy.GradPlaq
public import YMFlow.M1.Proofs.SmoothEnergy.Inv
public import YMFlow.M1.Defs.Lemmas
import YMFlow.Lib.Misc.Misc13

/-!
# SmoothEnergy: the law and `Υ` at a level, invariance of `Υ`
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K) {m : ℕ} (hm : F.Def m)

theorem Upsilon_inv (hE : SymInv (F.energyAt m hm)) (Θ : Sym (Torus (F.side m)))
    (U : Field (Torus (F.side m)) (SU N)) : F.Upsilon m hm (Θ.pull U) = F.Upsilon m hm U := by
  unfold Flow.Upsilon
  rw [(@Lib.Misc.S_pull _ _ _ F _ hm Θ U), hE Θ U]

end YMFlow.M1.SmoothEnergy
