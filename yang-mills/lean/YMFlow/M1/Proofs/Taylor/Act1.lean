module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Proofs.Taylor.QSmooth
public import YMFlow.M1.Proofs.Taylor.Quad
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
import YMFlow.Lib.Misc.Misc13
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Dimension.Finite
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor12

/-!
# The derivatives at the flat field of `A ↦ W^Λ(exp(sA))` (for Statement 6.5)

With `ŵ_s(A) = W^Λ(exp(sA)) = chart (torusSum a) univ 1 (s ι A)`: `Dŵ_s(0) = 0` (Statement 2.19 (2)) and
`D²ŵ_s(0)[X δ_e, Y δ_e'] = s² K^Λ(e, e') ⟨X, Y⟩` (Statement 6.3 (b), `coverForm_scalar`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ}

/-- `D²ŵ_s(0)[X δ_e, Y δ_e'] = s² K^Λ(e,e') ⟨X, Y⟩`. -/
theorem hess_what (hPR : PerRule.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (hhess : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y)
    (hsum : ∀ es, CoverFormSummable W.a 2 es) (L : ℕ+) (s : ℝ) (e e' : Link (Torus L)) (X Y : Lie N) :
    iteratedFDeriv ℝ 2 (Lib.Taylor.what W.a L s) 0 ![atLink e X, atLink e' Y] =
      s ^ 2 * (perKern L L W.kernel e e' * inner ℝ X Y) := by
  obtain ⟨hck, -, -, -, hder⟩ := hPR c Cj W L 1 ![e, e'] ![X, Y] (liftLink e)
    (by simpa using projLink_liftLink e)
  have hc : ContDiffAt ℝ 2 (chart (torusSum W.a (L := L)) Finset.univ 1) 0 :=
    (hck 1).of_le (WithTop.coe_le_coe.2 (by exact le_top))
  rw [Lib.Taylor.iter_what W.a L s hc]
  congr 1
  have e1 : (fun i => Lib.Misc.iotaU L ((![atLink e X, atLink e' Y] : Fin 2 → Field (Torus L) (Lie N)) i)) =
      fun i p => atLink ((![e, e'] : Fin 2 → Link (Torus L)) i) ((![X, Y] : Fin 2 → Lie N) i) p.1 := by
    funext i; fin_cases i <;> rfl
  rw [e1, hder]
  have e2 : ∀ fs : FibreLifts (![e, e'] : Fin (1 + 1) → Link (Torus L)),
      coverForm W.a (1 + 1) (Nat.le_add_left 1 1) (fs.links (liftLink e)) ![X, Y] =
        W.kernel (liftLink e) (fs 0).1 * inner ℝ X Y := by
    intro fs
    have : fs.links (liftLink e) = ![liftLink e, (fs 0).1] := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact Lib.Resolvent.coverForm_scalar W hhess hsum _ _ X Y
  rw [tsum_congr e2, tsum_mul_right]
  congr 1
  unfold perKern
  let eqv : FibreLifts (![e, e'] : Fin (1 + 1) → Link (Torus L)) ≃ {x : Link ℤ // projLink L x = e'} :=
    { toFun := fun fs => fs 0
      invFun := fun x i => ⟨x.1, by
        have : i = 0 := Subsingleton.elim _ _
        subst this; exact x.2⟩
      left_inv := fun fs => funext fun i => by fin_cases i; rfl
      right_inv := fun x => rfl }
  exact eqv.tsum_eq (fun x => W.kernel (liftLink e) x.1)

theorem cNorm_tsum_ne_top {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) :
    (∑' X : Finset (Link ℤ), cNorm (W.a X) X 1) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Cj 1)) ENNReal.ofReal_ne_top ?_
  refine le_trans (ENNReal.tsum_le_tsum fun X => ?_) (W.summable 1)
  refine le_mul_of_one_le_left (zero_le) ?_
  exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg W.c_pos.le (Nat.cast_nonneg _)))

/-- `Dŵ_s(0) = 0` (Statement 2.19 (2)). -/
theorem hasFDerivAt_what (hDN : DerivNorm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (L : ℕ+) (s : ℝ) :
    HasFDerivAt (Lib.Taylor.what W.a L s) (0 : Field (Torus L) (Lie N) →L[ℝ] ℝ) 0 := by
  have h := (hDN.2 W.a W.dep (fun X U => (W.smooth X U).of_le (WithTop.coe_le_coe.2 (by exact le_top)))
    W.gauge).2 (cNorm_tsum_ne_top W) L
  have h2 : HasFDerivAt (chart (torusSum W.a (L := L)) Finset.univ 1)
      (0 : (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) →L[ℝ] ℝ) ((s • Lib.Misc.iotaU L) 0) := by
    simpa using h
  have h3 := h2.comp (0 : Field (Torus L) (Lie N)) (s • Lib.Misc.iotaU L).hasFDerivAt
  have h4 : Lib.Taylor.what W.a L s = chart (torusSum W.a (L := L)) Finset.univ 1 ∘ (s • Lib.Misc.iotaU L) := by
    funext A; exact Lib.Taylor.what_eq W.a L s A
  rw [h4]
  simpa using h3

theorem perKern_symm (hPR : PerRule.Stmt N) (h2 : 2 ≤ N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (hhess : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y)
    (hsum : ∀ es, CoverFormSummable W.a 2 es) (L : ℕ+) (e e' : Link (Torus L)) :
    perKern L L W.kernel e e' = perKern L L W.kernel e' e := by
  obtain ⟨X, hX⟩ := Lib.SUChart.lie_nontrivial h2
  have hck := (hPR c Cj W L 0 ![e] ![X] (liftLink e) (by simpa using projLink_liftLink e)).1
  have hs : (fderiv ℝ (fderiv ℝ (Lib.Taylor.what W.a L 1)) 0) (atLink e X) (atLink e' X) =
      (fderiv ℝ (fderiv ℝ (Lib.Taylor.what W.a L 1)) 0) (atLink e' X) (atLink e X) :=
    ((Lib.Taylor.what_contDiffAt_zero W.a L 1 hck).isSymmSndFDerivAt (by simp)) _ _
  rw [Lib.Taylor.hess_eq_iter, Lib.Taylor.hess_eq_iter, hess_what hPR W hhess hsum, hess_what hPR W hhess hsum] at hs
  have hpos : inner ℝ X X ≠ 0 := by simpa using hX
  rw [real_inner_comm X X] at hs
  have hs' : perKern L L W.kernel e e' = perKern L L W.kernel e' e ∨ X = 0 := by
    simpa [mul_eq_mul_right_iff, hpos] using hs
  exact hs'.resolve_right hX

end YMFlow.M1.Taylor
