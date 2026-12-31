module

public import YMFlow.M2.Proofs.Start.KClass
public import YMFlow.Lib.OneStep.OneStep11

/-!
# l.start: the data `W_0 = W̃_m` of the comparison (09:424)

From M1 Normal (2.16) the admissible data `d_m` of `H_m` with the normalized family `a'_Y = F.Wterm m hm`, the
constants `K.c`, `K.C`, `C'_j`; the local action `W̃_m` (Lib `toLA`: the family is point symmetric and
vanishes at the flat field) is the action `W_0` of the data with `q = 0` (`wtData`). Its kernel is `K̃_m`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The constants `C'_j` of M1 Normal. -/
def nC (hNo : Normal.Stmt N ε K) : ℕ → ℝ := Classical.choose hNo.2.2

theorem nC_spec (hNo : Normal.Stmt N ε K) :
    (∀ j, 0 < nC hNo j) ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    ∃ d : AdmissibleData N K.c K.C (nC hNo) (F.side m) (F.βs m) (F.energyAt m hm),
      d.W.a = F.Wterm m hm ∧ d.E = (F.adm m hm).E ∧ d.τ = (F.adm m hm).τ ∧
      (∀ U, F.Wt m hm U = torusSum (F.Wterm m hm) U) ∧
      F.Kt m hm = d.W.kernel ∧
      (∀ (e e' : Link ℤ) (X Y : Lie N),
        coverForm (F.Wterm m hm) 2 one_le_two ![e, e'] ![X, Y] = d.W.hessian e e' X Y) ∧
      (∀ Y, F.Wterm m hm Y 1 = 0) ∧
      (∀ (j : ℕ) (hj : 1 ≤ j), (∀ es, CoverFormSummable (F.Wterm m hm) j es) ∧
        (coverForm (F.Wterm m hm) j hj).TransInv ∧ (coverForm (F.Wterm m hm) j hj).SymInv) ∧
      (m = 0 → (∀ X, d.E X = 0) ∧
        (∀ U : Field (Torus (F.side m)) (SU N), torusSum (F.Wterm m hm) U = wilsonAction U) ∧
        ∀ A : Link ℤ →₀ Lie N, (coverForm (F.Wterm m hm) 2 one_le_two).evalFin ![A, A] =
          ∑ p ∈ plaqAround A.support, ‖curl (⇑A) p‖ ^ 2) :=
  Classical.choose_spec hNo.2.2

/-- The admissible data of M1 Normal at the level `m`. -/
def nD (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    AdmissibleData N K.c K.C (nC hNo) (F.side m) (F.βs m) (F.energyAt m hm) :=
  Classical.choose ((nC_spec hNo).2 F m hm)

theorem nD_a (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    (nD hNo F m hm).W.a = F.Wterm m hm :=
  (Classical.choose_spec ((nC_spec hNo).2 F m hm)).1

theorem nD_kernel (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    F.Kt m hm = (nD hNo F m hm).W.kernel :=
  (Classical.choose_spec ((nC_spec hNo).2 F m hm)).2.2.2.2.1

theorem nD_flat (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) (Y : Finset (Link ℤ)) :
    (nD hNo F m hm).W.a Y 1 = 0 := by
  rw [nD_a]; exact (Classical.choose_spec ((nC_spec hNo).2 F m hm)).2.2.2.2.2.2.1 Y

/-- The family `a'_Y` is point symmetric (it is a normalized family). -/
theorem ptSym_wterm (F : Flow K) (m : ℕ) (hm : F.Def m) : YMFlow.Lib.OneStep.PtSym (F.Wterm m hm) := by
  cases m with
  | zero => exact YMFlow.Lib.OneStep.ptSym_normalize _
  | succ m => exact YMFlow.Lib.OneStep.ptSym_normalize _

theorem ptSym_nD (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    YMFlow.Lib.OneStep.PtSym (nD hNo F m hm).W.a := by
  rw [nD_a]; exact ptSym_wterm F m hm

/-- **The data `W_0 = W̃_m`** (`q = 0`). -/
@[expose] def wtData (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    Fin 1 → LocalAction N K.c (nC hNo) := fun _ =>
  YMFlow.Lib.OneStep.toLA (nD hNo F m hm).W (ptSym_nD hNo F m hm) (nD_flat hNo F m hm)

theorem wtData_a (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) (h : Fin 1) :
    (wtData hNo F m hm h).a = F.Wterm m hm := nD_a hNo F m hm

theorem wtData_kernel (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) (h : Fin 1) :
    (wtData hNo F m hm h).kernel = F.Kt m hm := (nD_kernel hNo F m hm).symm

theorem wtData_second (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) (h : Fin 1) :
    SecondDerivBounds (wtData hNo F m hm h).toLocalTerms K.C := (nD hNo F m hm).W_second

end YMFlow.M2.Proofs.Start
