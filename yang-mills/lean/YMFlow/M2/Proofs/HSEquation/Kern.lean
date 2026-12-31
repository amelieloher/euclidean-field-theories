module

public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.Misc.XS1

/-!
# HSEquation, helper: the averages `⟨g⟩(V)` as functions of `V`

Copied from the proof of M1 CondLaw (`Dens`, `Disint`, `Cond`), without the facts on Haar measure: the
density of `P̃_V` is jointly Borel, so `V ↦ P̃_V` is a kernel; `P̃_V` has mass at most one (it is a normalised
measure, or zero). With the Borel fields `A(U,V)`, `B(V)`, `χ(U,V)` (copied from BypartsP `KMeas`),
`V ↦ ⟨g⟩(V)` is Borel for a jointly Borel `g`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

instance (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    IsFiniteMeasure (F.condLaw m hm1 V) :=
  ⟨(Lib.Misc.condLaw_univ_le F m hm1 V).trans_lt ENNReal.one_lt_top⟩

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The integrand of `⟨g⟩(V)` is Borel in the fine variables for a `g` Borel in the fine field. -/
theorem measurable_integrand (hL : LogRadius N c₁) (hχ : Continuous χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hg : Measurable (fun A => g A (S.Bfld V))) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • g (S.Afld p.1 V) (S.Bfld V)) := by
  have h2a : Measurable (fun U : Field (Torus (F.side m)) (SU N) => S.Afld U V) :=
    (Lib.Misc.measurable_Ahat hL S).comp (Lib.Misc.measurable_Uprime S V)
  have h3a : Measurable (fun U : Field (Torus (F.side m)) (SU N) => S.chi U V) :=
    (Lib.Misc.measurable_chiHat hL hχ S).comp (Lib.Misc.measurable_Uprime S V)
  have h4 : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      g (S.Afld p.1 V) (S.Bfld V)) := (hg.comp h2a).comp measurable_fst
  exact (h3a.comp measurable_fst).smul h4

end YMFlow.M2.Proofs.HSEquation
