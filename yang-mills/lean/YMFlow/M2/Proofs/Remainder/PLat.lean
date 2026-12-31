module

public import YMFlow.M2.Proofs.Remainder.PChain3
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
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Torus.Torus11
public import YMFlow.Lib.Torus.Torus14

/-!
# `ℤ⁴ = Λ + Lℤ⁴` and the lifts of a torus link

Every point of `ℤ⁴` is uniquely `liftPt x + L z` (`ptEquiv`); the lifts of `projLink e` are the links
`e - L z` (`liftsEquiv`); translations by `L z` fix the periodic fields.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem proj_smul_L (z : Pt ℤ) : proj L ((L : ℤ) • z) = 0 := by
  funext k
  simp [proj]

theorem translate_periodic_L {G : Type} (z : Pt ℤ) (U : Field (Torus L) G) :
    translate ((L : ℤ) • z) (periodic L U) = periodic L U := by
  funext f
  simp only [translate, periodic, projLink, Lib.Misc.proj_add, proj_smul_L, add_zero]

theorem smul_divL {d : Pt ℤ} (h : proj L d = 0) : (L : ℤ) • Lib.Misc.qof L d = d := by
  funext k
  have hk : ((d k : ℤ) : ZMod (L : ℕ)) = 0 := congrFun h k
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
  simp only [Pi.smul_apply, smul_eq_mul, Lib.Misc.qof]
  exact Int.mul_ediv_cancel' hk

theorem divL_smul (z : Pt ℤ) : Lib.Misc.qof L ((L : ℤ) • z) = z := by
  funext k
  simp only [Lib.Misc.qof, Pi.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast L.ne_zero)

theorem proj_sub_eq_zero {x y : Pt ℤ} (h : proj L x = proj L y) : proj L (x - y) = 0 := by
  rw [Lib.Misc.proj_sub, h, sub_self]

/-- `(x, z) ↦ liftPt x + L z`. -/
def ptEquiv (L : ℕ+) : Pt (Torus L) × Pt ℤ ≃ Pt ℤ where
  toFun p := liftPt p.1 + (L : ℤ) • p.2
  invFun y := (proj L y, Lib.Misc.qof L (y - liftPt (proj L y)))
  left_inv p := by
    have h1 : proj L (liftPt p.1 + (L : ℤ) • p.2) = p.1 := by
      rw [Lib.Misc.proj_add, Lib.Torus.proj_liftPt, proj_smul_L, add_zero]
    ext1
    · exact h1
    · simp only [h1, add_sub_cancel_left, divL_smul]
  right_inv y := by
    simp only
    rw [smul_divL (by rw [Lib.Misc.proj_sub, Lib.Torus.proj_liftPt, sub_self]), add_sub_cancel]

theorem projLink_sub_smul (e : Link ℤ) (z : Pt ℤ) :
    projLink L ((e.1 - (L : ℤ) • z, e.2) : Link ℤ) = projLink L e := by
  simp only [projLink, Lib.Misc.proj_sub, proj_smul_L, sub_zero]

/-- The lifts of `projLink e` are `e - L z`. -/
def liftsEquiv (L : ℕ+) (e : Link ℤ) : Pt ℤ ≃ Lifts L (projLink L e) where
  toFun z := ⟨(e.1 - (L : ℤ) • z, e.2), projLink_sub_smul e z⟩
  invFun f := Lib.Misc.qof L (e.1 - f.1.1)
  left_inv z := by
    simp only [sub_sub_cancel, divL_smul]
  right_inv f := by
    have h1 : (projLink L f.1).1 = (projLink L e).1 := congrArg Prod.fst f.2
    have h2 : (projLink L f.1).2 = (projLink L e).2 := congrArg Prod.snd f.2
    simp only [projLink] at h1 h2
    apply Subtype.ext
    simp only
    rw [smul_divL (proj_sub_eq_zero h1.symm), sub_sub_cancel]
    exact Prod.ext rfl h2.symm

/-- The shift of a lift by `L z`. -/
def liftShift (L : ℕ+) (es : Link (Torus L)) (z : Pt ℤ) : Lifts L es ≃ Lifts L es where
  toFun f := ⟨(f.1.1 + (L : ℤ) • z, f.1.2), by rw [Lib.Torus.TB.projLink_add]; exact f.2⟩
  invFun f := ⟨(f.1.1 - (L : ℤ) • z, f.1.2), by
    rw [show ((f.1.1 - (L : ℤ) • z, f.1.2) : Link ℤ) = (f.1.1 + (L : ℤ) • (-z), f.1.2) by
      simp [sub_eq_add_neg], (@Lib.Torus.TB.projLink_add _)]; exact f.2⟩
  left_inv f := by simp
  right_inv f := by simp

end YMFlow.M2.Proofs.Remainder
