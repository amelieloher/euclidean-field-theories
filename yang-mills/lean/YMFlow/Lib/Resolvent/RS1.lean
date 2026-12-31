module

public import YMFlow.Lib.Resolvent.PK1

/-!
# YMFlow.Lib.Resolvent.RS1

Library subject `Resolvent`: declarations used by other proofs and the proof declaration
they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Kernels.AlgK` (`ColFin.adj`, `RowFin.adj`)
- `YMFlow.M3.Proofs.Kernels.AssG` (`Dker0_zero`, `colFin_D`, `rowFin_D`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

variable {N : ℕ} {S S' : Type}

/-! ## Finite range -/

lemma ColFin.adj {F : TKer N S S'} (h : ColFin F) : RowFin F.adj := fun z => (h z).imp fun _ hV c v hv => by
  show (F c v z).transpose = 0
  rw [hV c v hv, Matrix.transpose_zero]

lemma RowFin.adj {F : TKer N S S'} (h : RowFin F) : ColFin F.adj := fun z => (h z).imp fun _ hV c v hv => by
  show (F c z v).transpose = 0
  rw [hV c v hv, Matrix.transpose_zero]

/-! ## Finite range of `𝒟` -/

lemma Dker0_zero (X : Lie N) {e : Link ℤ} {x : Pt ℤ} (h : ∀ t, YMFlow.Lib.Taylor.Dm X t e x = 0) (n : Fin 3) :
    Dker0 X n e x = 0 := by
  rw [YMFlow.Lib.Taylor.Dker0_eq, show (fun t => YMFlow.Lib.Taylor.Dm X t e x) = fun _ => 0 from funext h,
    YMFlow.Lib.Taylor.tcM_zero_fun]

lemma colFin_D (X : Lie N) : ColFin (Dker0 X) := fun x =>
  ⟨YMFlow.Lib.Misc.sL x, fun n _ he => Dker0_zero X (fun t => YMFlow.Lib.Taylor.Dm_eq_zero X t he) n⟩

lemma rowFin_D (X : Lie N) : RowFin (Dker0 X) := fun e =>
  ⟨{e.1, e.tgt}, fun n _ hx => Dker0_zero X (fun t => YMFlow.Lib.Taylor.Dm_eq_zero' X t hx) n⟩

end YMFlow.Lib.Resolvent
