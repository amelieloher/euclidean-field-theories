module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Proofs.PertStep.Lin
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Defs.Admissible
import YMFlow.Lib.Misc.Misc29
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.pertstep, helper: Step 1 (`PartChange`)

Part (iii) holds iff (e.change) holds: by l.output the coefficient forms of the block average are the forms
`seriesForms` (and only these), and by x.jetform those of the reproduced expansion are `jetComb`; both are
indexed by the same pairs `(j, l)` ↔ `(h, l)`, `j = l + 2h - 2`. In degree `1` both vanish (l.output (i),
M1 DerivNorm (2)); the forms `G` may replace `D^lW_h(1)` by l.graphs (`PartDep`, weight `j ≥ 1`) and since
`G'_{0,2}` depends on `K` only.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The forms `G'_{h,l}` (`l ≥ 2`, weight `≤ 2q+1`) depend only on the inputs of these weights. -/
theorem gprime_congr {K : Construction N ε} (hDep : GraphsBound.PartDep K) (H : HaarChart N) (q : ℕ)
    (Kq : Kern) {G G' : ℕ → (l : ℕ) → Form N l}
    (hG : ∀ h l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → G h l = G' h l) {h l : ℕ} (hl : 2 ≤ l)
    (hw : l + 2 * h ≤ 2 * q + 3) : GprimeZ K H q Kq G h l = GprimeZ K H q Kq G' h l := by
  by_cases h0 : h = 0 ∧ l ≤ 2
  · simp only [GprimeZ, if_neg (show l ≠ 0 by omega), if_pos h0]
  · refine (hDep H Kq q q G G' (l + 2 * h - 2) (by omega) ?_).1 h l (by omega) rfl
    intro h' l' hl' _ h2
    split_ifs with hq
    · exact hG h' l' hl' (by omega)
    · rfl

/-- The coefficient forms agree in the weights `≤ 2q+1` iff (e.change) holds. -/
theorem series_iff_jet {K : Construction N ε} (hDep : GraphsBound.PartDep K) (hD : DerivNorm.Stmt N)
    (H : HaarChart N) (q : ℕ) (Kq : Kern) {G GW : ℕ → (l : ℕ) → Form N l}
    (hG : ∀ h l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → G h l = GW h l)
    (hI : ∀ h, GprimeZ K H q Kq GW h 1 = 0) (a : ℕ → ℝ) {c' : ℝ} {Cj' : ℕ → ℝ}
    (W' : Fin (q + 1) → LocalAction N c' Cj') :
    (∀ j, j ≤ 2 * q + 1 → ∀ l, seriesForms K H q Kq GW j l = jetComb q a (actionForms W') j l) ↔
      IsJetChange K H q Kq G a (actionForms W') := by
  constructor
  · intro hS h l hl hw
    have hc : 1 ≤ l ∧ l ≤ l + 2 * h - 2 + 2 ∧ (l + 2 * h - 2 + 2 - l) % 2 = 0 := by omega
    have e : (l + 2 * h - 2 + 2 - l) / 2 = h := by omega
    have := hS (l + 2 * h - 2) (by omega) l
    unfold seriesForms jetComb at this
    rw [if_pos hc, if_pos hc, e] at this
    rw [gprime_congr hDep H q Kq hG hl hw, this]
  · intro hJ j hj l
    unfold seriesForms jetComb
    split_ifs with hc
    · by_cases l1 : l = 1
      · subst l1
        rw [hI]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Lib.Misc.actionForms_one hD, smul_zero]
      · rw [← gprime_congr hDep H q Kq hG (by omega) (by omega)]
        exact hJ _ l (by omega) (by omega)
    · rfl

/-- **Step 1** (`PartChange`). -/
theorem partChange {K : Construction N ε} (hO : Output.Stmt N ε K) (hJ : JetForm.Stmt N)
    (hGB : GraphsBound.Stmt N ε K) (hD : DerivNorm.Stmt N) :
    _root_.YMFlow.M2.PertStep.PartChange N ε K := by
  intro q c Cj W Kq hhess hSD G hGW a c' Cj' W' H
  have hk : (W 0).kernel = Kq := Lib.Resolvent.kernel_eq_of_hessian K.two_le_N (W 0).toLocalTerms Kq hhess
  obtain ⟨-, hBA, huniq⟩ := hO.1 q c Cj W hSD H
  have hI := (hO.2.1 q c Cj W hSD H).2
  rw [hk] at hBA huniq hI
  rw [← series_iff_jet hGB.1 hD H q Kq hGW hI a W']
  constructor
  · rintro ⟨P, hP, hPeq⟩ j hj l
    have hPS := huniq P hP
    rw [hPS] at hPeq
    funext es
    ext Xs
    rw [hPeq j hj l es Xs, hJ.1 q c' Cj' a W' j l es Xs]
  · intro hS
    refine ⟨_, hBA, fun j hj l es Xs => ?_⟩
    rw [hS j hj l, hJ.1 q c' Cj' a W' j l es Xs]

end YMFlow.M2.Proofs.PertStep
