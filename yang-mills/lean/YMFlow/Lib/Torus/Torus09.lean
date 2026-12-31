module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor37
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus05

/-!
# YMFlow.Lib.Torus.Torus09

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Scaling.Trans`
- `YMFlow.M3.Proofs.Spin.Shift`
- `YMFlow.M3.Proofs.Spin.Ord1b`
- `YMFlow.M3.Proofs.Kernels.HypS`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}
variable {S S' : Type}

theorem commMagnetic_sub {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F F' : TKer N S S'}
    (h : F.CommMagnetic X dS dS') (h' : F'.CommMagnetic X dS dS') : (F - F').CommMagnetic X dS dS' := by
  intro u hu n s s' α β
  have hn : (n : ℕ) ≤ 2 := by omega
  have := congrFun (congrFun (YMFlow.Lib.Taylor.tcM_sub (((smM_magPhase X ((u 0 : ℝ) * dS.pos s 1)).mul
    (YMFlow.Lib.Taylor.smM_eval F (dS.shift u s) (dS'.shift u s'))).mul (smM_magPhase X (-((u 0 : ℝ) * dS'.pos s' 1))))
    (((smM_magPhase X ((u 0 : ℝ) * dS.pos s 1)).mul (YMFlow.Lib.Taylor.smM_eval F' (dS.shift u s) (dS'.shift u s'))).mul
    (smM_magPhase X (-((u 0 : ℝ) * dS'.pos s' 1)))) hn) α) β
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Matrix.sub_apply] at this
  simp only [YMFlow.Lib.Gaussian.eval_sub, Matrix.mul_sub, Matrix.sub_mul, Pi.sub_apply, Matrix.sub_apply]
  rw [this, h u hu n s s' α β, h' u hu n s s' α β]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem unit_apply' (i a : Dir) : ((unit i : Pt ℤ) a : ℝ) = if a = i then 1 else 0 := by
  simp only [unit, Pi.single_apply]
  split_ifs <;> simp

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem Ld_single (d : Dir → ℝ) (a : Dir) : Ld d (Pi.single a 1) = d a := by
  simp [Ld_apply, Pi.single_apply]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Set Complex
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The permutation `π` of the coordinates of the points. -/
def permPt (π : Equiv.Perm Dir) : Pt ℤ ≃ Pt ℤ where
  toFun x i := x (π.symm i)
  invFun x i := x (π i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma permPt_add (π : Equiv.Perm Dir) (x y : Pt ℤ) : permPt π (x + y) = permPt π x + permPt π y := rfl

lemma permPt_unit (π : Equiv.Perm Dir) (i : Dir) : permPt π (unit i) = unit (π i) := by
  funext j
  show (unit i : Pt ℤ) (π.symm j) = (unit (π i) : Pt ℤ) j
  unfold unit
  by_cases h : j = π i
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (by rw [← h', Equiv.apply_symm_apply])]

end YMFlow.Lib.Torus
