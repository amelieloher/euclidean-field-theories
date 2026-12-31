module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Paper.Defs.HS
public import YMFlow.Lib.Critical.Critical07
public import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.SUChart.SUChart10

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Image.Basic`
- `YMFlow.M2.Proofs.CovOps.Ad`
- `YMFlow.M2.Proofs.Laplace.Est`
- `YMFlow.M2.Proofs.TorusMoment.ZChart`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

/-- `|exp A|` is small for `A` small. -/
theorem exists_absSU_expSU_lt (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ A : Lie N, ‖A‖ < η → absSU (expSU A) < δ := by
  have hc : Continuous fun A : Lie N => absSU (expSU A) := YMFlow.Lib.Misc.continuous_absSU.comp continuous_expSU
  have h0 : absSU (expSU (0 : Lie N)) = 0 := by rw [YMFlow.Lib.SUChart.expSU_zero', YMFlow.Lib.SUChart.absSU_one' hN]
  obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 hc 0 δ hδ
  refine ⟨η, hη, fun A hA => ?_⟩
  have := h A (by simpa using hA)
  rw [h0, Real.dist_eq, sub_zero] at this
  exact lt_of_abs_lt this

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem adMat_transpose (X : Lie N) : (adMat X).transpose = -adMat X := by
  ext α β
  simp only [Matrix.transpose_apply, Matrix.neg_apply, YMFlow.Lib.Taylor.adMat_apply]
  rw [inner_brk, real_inner_comm]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Set
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `U^𝒯` is one on the tree. -/
theorem treeFix_tree (K : Construction N ε) {Lc : ℕ+} (U : Field (Torus (K.fineSide Lc)) (SU N))
    (e : Link (Torus (K.fineSide Lc))) (he : inTreeT K.b e) : treeFix K U e = 1 := by
  rw [treeFix, YMFlow.Lib.Critical.treeGaugeT_eq]
  exact YMFlow.Lib.Graphs.gaugeAct_gP_tree rfl 1 U e he

/-- A field of `𝒱_r` is `exp A` after gauge fixing, `A = 0` on `𝒯`, `|A_e| ≤ 2r`. -/
theorem exists_log_Laplace (K : Construction N ε) {Lc : ℕ+} {r : ℝ} (hr : 0 ≤ r)
    (hlog : ∀ V : SU N, absSU V ≤ r → ∃! X : Lie N, ‖X‖ ≤ 2 * r ∧ expSU X = V)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : U ∈ regionV K Lc r) :
    ∃ A : Field (Torus (K.fineSide Lc)) (Lie N), (∀ e, inTreeT K.b e → A e = 0) ∧
      (∀ e, ‖A e‖ ≤ 2 * r) ∧ treeFix K U = expField A := by
  choose A hA hAu using fun e => hlog (treeFix K U e) (hU e)
  refine ⟨A, fun e he => ?_, fun e => (hA e).1, funext fun e => (hA e).2.symm⟩
  refine (hAu e 0 ⟨by simp; positivity, ?_⟩).symm
  rw [treeFix_tree K U e he, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

/-- `dirDeriv` of `g ∘ θ_v` is that of `g` at the translated links. -/
theorem dirDeriv_translate (g : Field ℤ (SU N) → ℝ) (v : Pt ℤ) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) :
    dirDeriv (fun A => g (translate v (expField A))) 0 es Xs =
      dirDeriv (fun A => g (expField A)) 0 (fun i => ((es i).1 - v, (es i).2)) Xs := by
  unfold dirDeriv
  congr 2
  funext t
  show g (translate v (expField _)) = g (expField _)
  congr 1
  funext l
  simp only [translate, expField, zero_add, Finset.sum_apply, Pi.smul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [atLink, Pi.single_apply, YMFlow.Lib.Torus.shift_eq_iff]

end YMFlow.Lib.SUChart
