module

public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.M3.Proofs.Joint.Clause2
public import YMFlow.M3.Proofs.Joint.Restr
public import YMFlow.Lib.Ward.RL2
public import YMFlow.Lib.Resolvent.RX2

/-!
# x.joint, helper: `(𝒦_f + Q'*Q')𝒟∘ = 0` (B:431)

`Q'(f,e)` vanishes unless `e` lies in the window `qWin f` of the coarse link `f` (`q_f` depends only on the links of
`XB` translated to `bf`); for every `e` only finitely many `f` have `e` in their window. Products and triple products
of kernels with finitely many nonzero entries in the summed rows or columns converge; with `Q'𝒟∘ = 0` and
`𝒦_f𝒟∘ = 0` this gives `(𝒦_f + Q'*Q')𝒟∘ = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (QprimeKer_eq_zero finite_qWin qWin)

variable {N : ℕ} {ε : ℝ}

/-! ## Products of kernels with finite rows or columns -/

section Fin

variable {S S' S'' S''' : Type}

end Fin

theorem finite_Dker0_row (X : Lie N) (e : Link ℤ) : {x | ∃ a, Dker0 X a e x ≠ 0}.Finite := by
  refine ({e.1, e.tgt} : Finset (Pt ℤ)).finite_toSet.subset fun x hx => ?_
  obtain ⟨a, ha⟩ := hx
  by_contra h
  exact ha (by rw [Dker0_eq, show (fun t => Dm X t e x) = fun _ => 0 from funext fun t => Dm_eq_zero' X t h,
    tcM_zero_fun])

theorem Dker0_mulSummable {S : Type} (X : Lie N) (G : TKer N (Pt ℤ) S) : (Dker0 X).MulSummable G :=
  YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ (finite_Dker0_row X)

end YMFlow.M3.Proofs.Joint
