module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Torus.Torus07

/-!
# YMFlow.Lib.Resolvent.Resolvent07

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Spin.Inv`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The point inversion `x ↦ -x`. -/
def invSym : Sym ℤ := ⟨1, fun _ => true, 0⟩

theorem linkInv_linkInv (f : Link ℤ) : YMFlow.Lib.Torus.flipLink (YMFlow.Lib.Torus.flipLink f) = f := by
  refine Prod.ext ?_ rfl
  simp only [YMFlow.Lib.Torus.flipLink]
  abel

theorem invSym_pull {G : Type} [Group G] (U : Link ℤ → G) (f : Link ℤ) :
    invSym.pull U f = (U (YMFlow.Lib.Torus.flipLink f))⁻¹ := by
  have h : invSym.apply f.1 = -f.1 := by
    funext k
    show (if true = true then (-1 : ℤ) else 1) * f.1 k + 0 = -f.1 k
    simp
  have h2 : invSym.applyLink f = (YMFlow.Lib.Torus.flipLink f, false) := by
    show (if invSym.flip (invSym.perm f.2) then ((invSym.apply f.1 - unit (invSym.perm f.2), invSym.perm f.2),
      false) else ((invSym.apply f.1, invSym.perm f.2), true)) = _
    rw [h, if_pos (show invSym.flip (invSym.perm f.2) = true from rfl)]
    rfl
  simp [Sym.pull, h2]

theorem psi_linkInv (f : Link ℤ) : YMFlow.Lib.Laplace.th1 (YMFlow.Lib.Torus.flipLink f) = -YMFlow.Lib.Laplace.th1 f := by
  unfold YMFlow.Lib.Laplace.th1 YMFlow.Lib.Torus.flipLink
  dsimp only
  split_ifs with h
  · have hu : ((unit f.2 : Pt ℤ) 0) = 0 := by rw [h]; simp [unit]
    simp [hu]
  · simp

theorem pull_magField (X : Lie N) (t : ℝ) : invSym.pull (magField X t) = magField X t := by
  funext f
  rw [invSym_pull, YMFlow.Lib.Misc.magField_th1, YMFlow.Lib.Misc.magField_th1, psi_linkInv, YMFlow.Lib.SUChart.expSU_inv, mul_neg, neg_neg]

end YMFlow.Lib.Resolvent
