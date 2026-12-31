module
public import YMFlow.M1.Statements.Compare
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import YMFlow.M1.Statements.Facts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.OneStep
public import Mathlib.Analysis.Matrix.Order
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor12

/-!
# Statement 6.11: from `f` to `h = f ∘ zeroTree` and the derivative of the interpolated gradient

`interpGrad f e A' B = Gh h e A'` for `A'` vanishing on the tree and `e` free (the Gaussian field
vanishes on the tree almost surely), `ZExp f = E h(J + T x)`, the differentiability of
`X ↦ f_{[e]}(A + X 1_{e'}, B)` and the value of `interpDiv`.
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace YMFlow.M1.Interpolation

variable {N : ℕ} {ε : ℝ} {L : ℕ+}

theorem XX_tree {ι : Type} [Fintype ι] {b : ℕ} {A J : Field (Torus L) (Lie N)}
    {T : EuclideanSpace ℝ ι →L[ℝ] Field (Torus L) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) (hJ : ∀ e, inTreeT b e → J e = 0) {x : EuclideanSpace ℝ ι}
    (hx : ∀ e, inTreeT b e → T x e = 0) (θ : ℝ) : ∀ e, inTreeT b e → Lib.Taylor.XX A J T θ x e = 0 :=
  fun e he => by simp [Lib.Taylor.XX, hA e he, hJ e he, hx e he]

section Concrete

variable {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) (hKF : KForm.Stmt N ε K)
  (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))

include hFl hKF in
theorem ae_Tx :
    ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1))),
      ∀ e, inTreeT K.b e → Lib.Graphs.Tcl N (F.side m) x e = 0 :=
  Lib.Graphs.ae_tree_zero K.b _ (Lib.Misc.gamma_psd hFl hKF F m hm1) fun e he => Lib.Graphs.gamma_tree_left F m hm1 he e

include hFl hKF in
theorem interpGrad_eq_Gh
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) {A' : Field (Torus (F.side m)) (Lie N)}
    (hA' : ∀ e, inTreeT K.b e → A' e = 0) {e : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e) :
    F.interpGrad m hm1 f e A' B =
      Lib.Taylor.Gh (multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))
        (fun A'' => f (zeroTree K.b A'') B) (F.JL m hm1 B) (Lib.Graphs.Tcl N (F.side m)) e A' := by
  unfold Flow.interpGrad Lib.Taylor.Gh
  refine intervalIntegral.integral_congr fun θ _ => integral_congr_ae ?_
  filter_upwards [ae_Tx hFl hKF F m hm1] with x hx
  exact Lib.Graphs.coordGrad_zeroTree K.b (fun A'' => f A'' B)
    (XX_tree (T := Lib.Graphs.Tcl N (F.side m)) hA' (fun e he => Lib.Graphs.JL_tree F m hm1 B he) hx θ) he

include hFl hKF in
theorem ZExp_eq
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    F.ZExp m hm1 f B = ∫ x, f (zeroTree K.b (F.JL m hm1 B + Lib.Graphs.Tcl N (F.side m) x)) B
      ∂(multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1))) := by
  unfold Flow.ZExp gaussExpT
  refine integral_congr_ae ?_
  filter_upwards [ae_Tx hFl hKF F m hm1] with x hx
  have : zeroTree K.b (F.JL m hm1 B + Lib.Graphs.Tcl N (F.side m) x) = F.JL m hm1 B + Lib.Graphs.Tcl N (F.side m) x :=
    Lib.Graphs.zeroTree_eq_self fun e he => by simp [Lib.Graphs.JL_tree F m hm1 B he, hx e he]
  rw [this]
  rfl

end Concrete

end YMFlow.M1.Interpolation
