module

public import YMFlow.M2.Proofs.PertConv.JK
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
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Laplace.Laplace07
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.pertconv, helper: the linear invariance properties of forms

`Q2` (symmetric, invariant under translations, the symmetries of `ℤ⁴` and conjugation, vanishing on
gradients) is closed under linear combinations; `P2 = Q2 ∧ (Maxwell coefficient 0)` and `P3` under
differences.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ}

theorem vanishes_sub {l : ℕ} {F G : Form N l} (hF : F.VanishesOnGrad) (hG : G.VanishesOnGrad) :
    (F - G).VanishesOnGrad := fun A i φ => by
  rw [Lib.Gaussian.evalFin_sub, hF A i φ, hG A i φ, sub_zero]

theorem isSymm_smul {l : ℕ} (r : ℝ) {F : Form N l} (hF : F.IsSymm) : (r • F).IsSymm :=
  fun σ es X => by
    show r • F (es ∘ σ) (X ∘ σ) = r • F es X
    rw [hF σ es X]

theorem transInv_smul {l : ℕ} (r : ℝ) {F : Form N l} (hF : F.TransInv) : (r • F).TransInv :=
  fun x es => by
    show r • F _ = r • F es
    rw [hF x es]

theorem symInv_smul {l : ℕ} (r : ℝ) {F : Form N l} (hF : F.SymInv) : (r • F).SymInv := fun σ => by
  have e : Form.pull σ (r • F) = r • Form.pull σ F := by
    funext es
    simp only [Form.pull, Pi.smul_apply]
    rw [smul_comm]
  rw [e, hF σ]

theorem conjInv_smul {l : ℕ} (r : ℝ) {F : Form N l} (hF : F.ConjInv) : (r • F).ConjInv :=
  fun V es Xs => by
    show r • F es _ = r • F es Xs
    rw [hF V es Xs]

/-- The linear properties of degree two. -/
def Q2 {l : ℕ} (F : Form N l) : Prop :=
  F.IsSymm ∧ F.TransInv ∧ F.SymInv ∧ F.ConjInv ∧ F.VanishesOnGrad

theorem Q2.sub {l : ℕ} {F G : Form N l} (hF : Q2 F) (hG : Q2 G) : Q2 (F - G) :=
  ⟨Lib.Misc.isSymm_sub hF.1 hG.1, Lib.Misc.transInv_sub hF.2.1 hG.2.1, Lib.Misc.symInv_sub hF.2.2.1 hG.2.2.1,
    Lib.Haar.conjInv_sub hF.2.2.2.1 hG.2.2.2.1, vanishes_sub hF.2.2.2.2 hG.2.2.2.2⟩

theorem Q2.smul {l : ℕ} (r : ℝ) {F : Form N l} (hF : Q2 F) : Q2 (r • F) :=
  ⟨isSymm_smul r hF.1, transInv_smul r hF.2.1, symInv_smul r hF.2.2.1, conjInv_smul r hF.2.2.2.1,
    Lib.Misc.vanishes_smul r hF.2.2.2.2⟩

theorem Q2.zero {l : ℕ} : Q2 (0 : Form N l) := by
  have h : Q2 ((0 : Form N l) - 0) := by
    refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun σ => ?_, fun _ _ _ => rfl, fun A i φ => ?_⟩
    · funext es
      simp only [Form.pull, Pi.sub_apply, sub_self, Pi.zero_apply, smul_zero]
    · unfold Form.evalFin
      exact Finset.sum_eq_zero fun _ _ => by simp
  simpa using h

theorem Q2.add {l : ℕ} {F G : Form N l} (hF : Q2 F) (hG : Q2 G) : Q2 (F + G) := by
  have := hF.sub (Q2.zero.sub hG)
  simpa using this

theorem Q2.sum {l : ℕ} {ι : Type} (s : Finset ι) (F : ι → Form N l) (h : ∀ i ∈ s, Q2 (F i)) :
    Q2 (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Q2.zero (N := N) (l := l))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem P2.sub {F G : Form N 2} (hF : P2 F) (hG : P2 G) : P2 (F - G) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hF
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hG
  have h := (Q2.sub ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ : Q2 (F - G))
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  have := Lib.Laplace.hasMaxwell_sub a6 b6
  rw [sub_zero] at this
  rwa [Lib.Resolvent.formKern_sub]

theorem P3.sub {l : ℕ} {F G : Form N (l + 1)} (hF : P3 F) (hG : P3 G) : P3 (F - G) :=
  ⟨Lib.Misc.transInv_sub hF.1 hG.1, vanishes_sub hF.2 hG.2⟩

end YMFlow.M2.Proofs.PertConv
