module

public import YMFlow.M2.Proofs.PertConv.Props
public import YMFlow.M2.Proofs.PertConv.Rec3
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Paper.Defs.S6
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Ring.GeomSum
import YMFlow.Lib.Haar.Haar06
import YMFlow.Lib.Laplace.Laplace06
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.Misc.Misc29
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep07
import YMFlow.Lib.Series.Series10

/-!
# x.pertconv, helper: the data of the proof and the facts at each level

`Setup` bundles the listed statements, the chart and the sequence `(W_m, a_m)`. At each level `m`:
`G_m(h,1) = 0`, the invariance properties of `G_m(h,l) = D^lW_{m,h}(1)`, finiteness at the rate `c_m/2`,
the Maxwell coefficients and (e.change) (`IsJetChange`, x.pertstep Step 1).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The hypotheses and the data of x.pertconv. -/
structure Setup (N : ℕ) (ε : ℝ) (K : Construction N ε) where
  q : ℕ
  hq : 1 ≤ q
  c : ℕ → ℝ
  Cj : ℕ → ℕ → ℝ
  W : (m : ℕ) → Fin (q + 1) → LocalAction N (c m) (Cj m)
  a : ℕ → ℕ → ℝ
  hL : ∀ m, M2.PertLevel K q m (W m)
  hR : ∀ m, M2.Reproduces K q (W m) (a m) (W (m + 1))
  hPS : M2.PertStep.Stmt N ε K
  hGC : M2.GraphsChange.Stmt N ε K
  hSA : M2.ScalingAll.Stmt N ε K
  hKm : M2.KmAll.Stmt N ε K
  hAc : M2.Actions.Stmt N
  hGD : M2.GaugeDiff.Stmt N
  hGB : M2.GraphsBound.Stmt N ε K
  hQF : M2.QuadForm.Stmt N
  hDN : DerivNorm.Stmt N
  hFl : Fluctuation.Stmt N ε K
  H : HaarChart N

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

/-- `G_{m,h,l} = D^lW_{m,h}(1)`. -/
def G (m h l : ℕ) : Form N l := actionForms (S.W m) h l

theorem G_one (m h : ℕ) : S.G m h 1 = 0 := Lib.Misc.actionForms_one S.hDN (S.W m) h

theorem G_big (m h l : ℕ) (hh : ¬ h < S.q + 1) : S.G m h l = 0 := by
  unfold G actionForms
  split_ifs <;> rfl

theorem G_symm (m h l : ℕ) : (S.G m h l).IsSymm := Lib.Misc.actionForms_symm S.hGD.1 (S.W m) h l

theorem G_transInv (m h l : ℕ) : (S.G m h l).TransInv := Lib.OneStep.actionForms_transInv (S.W m) h l

theorem G_symInv (m h l : ℕ) : (S.G m h l).SymInv := by
  unfold G actionForms
  split_ifs with hl hh
  · exact Lib.Series.coverForm_symInv_LA S.hPS.1.2 _ l hl
  all_goals
    intro σ
    funext es
    simp only [Form.pull, Pi.zero_apply, smul_zero]

theorem G_conjInv (m h l : ℕ) : (S.G m h l).ConjInv := by
  unfold G actionForms
  split_ifs with hl hh
  · exact Lib.Haar.coverForm_conjInv _ hl
  all_goals exact fun _ _ _ => rfl

theorem G_fin (m h l : ℕ) : (S.G m h l).wnorm (S.c m / 2) ≠ ⊤ := by
  unfold G actionForms
  split_ifs with hl hh
  · exact Lib.OneStep.wnorm_cover_ne_top S.hDN _ l hl
  all_goals rw [Lib.OneStep.wnorm_zero]; exact ENNReal.zero_ne_top

theorem c_pos (m : ℕ) : 0 < S.c m := (S.W m 0).c_pos

/-- The forms `D^lW_{m,h}(1)` are gauge invariant up to every order. -/
theorem G_gauge (m h n : ℕ) (hn : 1 ≤ n) : GaugeInvUpTo n fun l => S.G m h l := by
  by_cases hh : h < S.q + 1
  · refine Lib.Misc.gaugeInvUpTo_congr (S.hGD.1 _ _ (S.W m ⟨h, hh⟩).toLocalTerms n hn) fun l hl _ => ?_
    simp only [dif_pos hl]
    exact (Lib.Misc.actionForms_eq (S.W m) hh hl).symm
  · refine Lib.Misc.gaugeInvUpTo_congr (S.hGD.1 _ _ (Lib.Misc.zeroLT (S.c_pos m)) n hn) fun l hl _ => ?_
    simp only [dif_pos hl]
    rw [S.G_big m h l hh]
    exact Lib.OneStep.coverForm_zero hl

/-- The zero family is gauge invariant up to every order. -/
theorem zero_gauge (hPL : M2.GaugeDiff.PartLocal N) (n : ℕ) (hn : 1 ≤ n) :
    GaugeInvUpTo n fun l => (0 : Form N l) := by
  refine Lib.Misc.gaugeInvUpTo_congr (hPL _ _ (Lib.Misc.zeroLT (N := N) one_pos) n hn) fun l hl _ => ?_
  simp only [dif_pos hl]
  exact Lib.OneStep.coverForm_zero hl

/-- `D²W_{m,h}(1)` vanishes on gradients (x.gaugeobs with the zero family). -/
theorem G_vanish2 (m h : ℕ) : (S.G m h 2).VanishesOnGrad := by
  have := S.hGD.2 2 one_le_two (fun l => S.G m h l) (fun l => (0 : Form N l))
    (S.G_gauge m h 2 one_le_two) (zero_gauge S.hGD.1 2 one_le_two)
    fun l hl hl2 => by
      have : l = 1 := by omega
      subst this
      exact S.G_one m h
  simpa using this

theorem G_Q2 (m h : ℕ) : Q2 (S.G m h 2) :=
  ⟨S.G_symm m h 2, S.G_transInv m h 2, S.G_symInv m h 2, S.G_conjInv m h 2, S.G_vanish2 m h⟩

theorem G_maxwell (m h : ℕ) (hh : 1 ≤ h) : (M2.QuadForm.formKern (S.G m h 2)).HasMaxwell 0 := by
  have := Lib.Laplace.maxwell_actionForms (S.hL m) h
  rwa [if_neg (by omega)] at this

theorem G_P2 (m h : ℕ) (hh : 1 ≤ h) : P2 (S.G m h 2) :=
  ⟨S.G_symm m h 2, S.G_transInv m h 2, S.G_symInv m h 2, S.G_conjInv m h 2, S.G_vanish2 m h,
    S.G_maxwell m h hh⟩

/-- (e.change) at every level (x.pertstep Step 1). -/
theorem jet (m : ℕ) :
    M2.IsJetChange K S.H S.q (Kseq K.params m) (actionForms (S.W m)) (S.a m) (actionForms (S.W (m + 1))) :=
  (S.hPS.2.1 S.q (S.c m) (S.Cj m) (S.W m) (Kseq K.params m) (S.hL m).1 (S.hL m).2.2.2
    (actionForms (S.W m)) (fun _ _ _ _ => rfl) (S.a m) _ _ (S.W (m + 1)) S.H).1 (S.hR m)

end Setup

end YMFlow.M2.Proofs.PertConv
