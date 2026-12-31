module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.OneStep.XU1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs07
import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.XS1
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Torus.Torus11

/-!
# Statement 6.4(d)
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ}

theorem torusTermwise_W {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) {L : ℕ+} (κ s : ℝ)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 2)
    (f : Field (Torus L) (Lie N) → ℝ)
    (hf : ∀ A, f A = ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
      κ * torusTerm (W.a Y) x (expField (s • A))) :
    Data.TorusTermwise (torusDecompOf L W.a κ s) f := by
  have h := Lib.OneStep.coverTerms_torus L W.a κ s W.dep (fun Y V => Lib.OneStep.contDiffAt_of_isCk W Y V 6)
  have hreal := Lib.Torus.realizes_torusDecompOf W.a κ s f hf (by
    intro A
    have hle : ∀ i : Pt (Torus L) × Finset (Link ℤ),
        ENNReal.ofReal |κ * torusTerm (W.a i.2) i.1 (expField (s • A))| ≤
          ENNReal.ofReal |κ| * supDeriv (torusTerm (W.a i.2) i.1) (torusImage i.1 i.2) 0 := by
      intro i
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul' le_rfl (Lib.OneStep.abs_le_supDeriv_zero _ _ _)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lib.OneStep.W_fin W 0))
  exact (Lib.OneStep.CoverTerms.torusTermwise h) hS hC hs0 hs1 f hreal (fun l _ => Lib.OneStep.W_fin W l)

end YMFlow.M2.Proofs.Remainder
