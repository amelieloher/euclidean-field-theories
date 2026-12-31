module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Critical.Critical08
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor34
public import YMFlow.Lib.Torus.Torus07

/-!
# YMFlow.Lib.Taylor.Taylor37

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.PolyGen.Kc`
- `YMFlow.M3.Proofs.Scaling.Taylor`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tcM_sub' {F G : ℝ → LieEnd N} (hF : SmoothM F) (hG : SmoothM G) {j : ℕ} (hj : j ≤ 2) :
    tcM j (fun t => F t - G t) = tcM j F - tcM j G := by
  rw [show (fun t => F t - G t) = fun t => F t + -G t from funext fun t => sub_eq_add_neg _ _,
    tcM_add hF hG.neg hj, YMFlow.Lib.Critical.tcM_neg hG hj, sub_eq_add_neg]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow

theorem taylorCoeff_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {n : ℕ} (hn : n ≤ 2) :
    taylorCoeff n (fun t => f t - g t) = taylorCoeff n f - taylorCoeff n g := by
  simp only [sub_eq_add_neg]
  rw [taylorCoeff_add hf hg.neg hn, YMFlow.Lib.Torus.taylorCoeff_fun_neg]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow
variable {ι κ μ : Type} [Fintype κ]

theorem tcM_sub {M M' : ℝ → Matrix ι μ ℝ} (h : SmM M) (h' : SmM M') {n : ℕ} (hn : n ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M t - M' t) = YMFlow.Lib.Taylor.tcM_Scaling n M - YMFlow.Lib.Taylor.tcM_Scaling n M' := by
  funext a c
  exact taylorCoeff_sub (h a c) (h' a c) hn

end YMFlow.Lib.Taylor
