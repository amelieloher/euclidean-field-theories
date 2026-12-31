module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Critical.Critical04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor06

/-!
# YMFlow.Lib.Misc.Misc15

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.PolyGen.Pair`
- `YMFlow.M3.Proofs.Spin.Frame`
- `YMFlow.M3.Proofs.PolyGen.Kc`
- `YMFlow.M3.Proofs.Kernels.QData`
- `YMFlow.M3.Proofs.Spin.Tc`
- `YMFlow.M3.Proofs.Kernels.AssS`
- `YMFlow.M3.Proofs.Spin.Dop`
- `YMFlow.M3.Proofs.Vertex.DA0`
- `YMFlow.M3.Proofs.Ward.TK3`
- `YMFlow.M3.Proofs.Ward.InvG`
- `YMFlow.M3.Proofs.Scaling.DMat`
- `YMFlow.M3.Proofs.Ward.OneP`
- `YMFlow.M3.Proofs.Compositions.Product`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ}

theorem rh_neg (x y : Dir → ℝ) : YMFlow.Lib.Misc.kU (-x) (-y) = YMFlow.Lib.Misc.kU x y := by
  simp only [YMFlow.Lib.Misc.kU, Pi.neg_apply]; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `d(e,e') = m_e - m_{e'}`. -/
def dv (e e' : Link ℤ) : Dir → ℝ := midpt e - midpt e'

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem enorm4_le_of {v : Dir → ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs : ∀ i, |v i| ≤ s) : enorm4 v ≤ 2 * s := by
  unfold enorm4
  rw [show 2 * s = Real.sqrt ((2 * s) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  refine Real.sqrt_le_sqrt ?_
  have h : ∀ i, v i ^ 2 ≤ s ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs i) 2
  simp only [esq, Fin.sum_univ_four]
  nlinarith [h 0, h 1, h 2, h 3]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Set
open scoped ContDiff
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The index `(i,α)` of a link field component. -/
abbrev Ix (N : ℕ) : Type := Dir × LieIdx N

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix Filter Topology
open YMFlow
variable {N : ℕ}

theorem tc_const_mul (c : ℝ) {f : ℝ → ℝ} {j : ℕ} (hf : ContDiffAt ℝ j f 0) :
    taylorCoeff j (fun t => c * f t) = c * taylorCoeff j f := by
  rw [YMFlow.Lib.Misc.taylorCoeff_mul contDiffAt_const hf, Finset.sum_eq_single 0]
  · simp [tc_const]
  · intro a _ ha; simp [tc_const, ha]
  · simp

theorem tc_neg {f : ℝ → ℝ} {j : ℕ} (hf : ContDiffAt ℝ j f 0) :
    taylorCoeff j (fun t => -f t) = -taylorCoeff j f := by
  have := tc_const_mul (-1) hf
  simpa using this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {S S' : Type}

lemma pos_inv_link (e : Link ℤ) : linkSites.pos (linkSites.inv e) = -linkSites.pos e := by
  funext a
  show (((-e.1 - YMFlow.unit e.2 : Pt ℤ) a : ℤ) : ℝ) + ((1 / 2 : ℝ) • Pi.single e.2 (1 : ℝ) : Dir → ℝ) a =
    -(((e.1 a : ℤ) : ℝ) + ((1 / 2 : ℝ) • Pi.single e.2 (1 : ℝ) : Dir → ℝ) a)
  by_cases ha : a = e.2
  · subst ha; simp [YMFlow.unit]; ring
  · simp [YMFlow.unit, ha]

lemma pos_inv_pt (x : Pt ℤ) : ptSites.pos (ptSites.inv x) = -ptSites.pos x := ptR_neg x

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The power series of `log(1 + Y)`. -/
def logPS (N : ℕ) : FormalMultilinearSeries ℂ (YMFlow.Lib.SUChart.Mat N) (YMFlow.Lib.SUChart.Mat N) :=
  FormalMultilinearSeries.ofScalars (YMFlow.Lib.SUChart.Mat N) YMFlow.Lib.SUChart.logCoeff

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem Upsilon_zero (X : Lie N) (x y : Dir → ℝ) : Upsilon X 0 x y = 1 := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq, mul_zero, YMFlow.Lib.SUChart.ex_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {N : ℕ} {S S' : Type}

theorem Upsilon_mul_symm (X : Lie N) (t : ℝ) (x y : Dir → ℝ) : Upsilon X t x y * Upsilon X t y x = 1 := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq, ← YMFlow.Lib.SUChart.ex_add]
  have : kU x y * t + kU y x * t = 0 := by unfold kU; ring
  rw [this, YMFlow.Lib.SUChart.ex_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem transField_zero_at (X : Lie N) (t : ℝ) {A : Field ℤ (Lie N)} {e : Link ℤ} (h : A e = 0) :
    transField X t A e = magField X t e := by
  simp only [transField, h, matAct_zero, YMFlow.Lib.SUChart.expSU_zero', one_mul]

theorem finDiff_transField (X : Lie N) (t : ℝ) {S : Finset (Link ℤ)} {A : Field ℤ (Lie N)}
    (hA : ∀ e ∉ S, A e = 0) : FinDiff (magField X t) (transField X t A) := by
  refine S.finite_toSet.subset fun f hf => ?_
  by_contra h
  exact hf (transField_zero_at X t (hA f h)).symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open YMFlow
variable {N : ℕ}

theorem inner_matAct (M : LieEnd N) (Y : Lie N) (α : LieIdx N) :
    inner ℝ (lieBasis N α) (matAct M Y) = ∑ γ, M α γ * inner ℝ (lieBasis N γ) Y := by
  simp only [matAct, inner_sum, inner_smul_right, YMFlow.Lib.SUChart.Colour.inner_basis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_BY_le {S : Finset (Link ℤ)} {A : Field ℤ (Lie N)} (hA : ∀ e ∉ S, A e = 0) (Y : Finset (Link ℤ)) :
    ‖YMFlow.Lib.Series.BY_Image A Y‖ ≤ massS S A := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun f => ?_
  simp only [YMFlow.Lib.Series.BY_Image]
  by_cases h : (f : Link ℤ) ∈ S
  · exact Finset.single_le_sum (f := fun e => ‖A e‖) (fun _ _ => norm_nonneg _) h
  · rw [hA _ h, norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open YMFlow
variable {N : ℕ}

theorem Upsilon_transpose (X : Lie N) (t : ℝ) (x y : Dir → ℝ) : (Upsilon X t x y)ᵀ = Upsilon X t y x := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.ex_transpose]
  congr 1
  simp only [kU]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open YMFlow
variable {N : ℕ} {S S₀ S' : Type}

/-- `A_m = [t^m] exp(t ad_X)`. -/
def Am (X : Lie N) (m : ℕ) : LieEnd N := YMFlow.Lib.Taylor.tcM_Scaling m (fun t => YMFlow.Lib.SUChart.ex (adMat X) t)

theorem tcM_ex_mul (X : Lie N) (σ : ℝ) (m : ℕ) : YMFlow.Lib.Taylor.tcM_Scaling m (fun t => YMFlow.Lib.SUChart.ex (adMat X) (σ * t)) = σ ^ m • Am X m :=
  YMFlow.Lib.Taylor.tcM_comp_mul σ (fun t => YMFlow.Lib.SUChart.ex (adMat X) t) m

end YMFlow.Lib.Misc
