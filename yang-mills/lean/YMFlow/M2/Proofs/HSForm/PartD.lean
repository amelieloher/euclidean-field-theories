module
public import YMFlow.Paper.Defs.HS
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Algebra.Algebra.Operations
public import YMFlow.M2.Statements.Linear
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Haar.Haar05
import YMFlow.Lib.Haar.PB2
import YMFlow.Lib.Misc.Misc14

/-!
# Part (d) of x.hsform: the Hodge estimate for a law
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSForm

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem lintegral_le_haar {μ : Measure (ι → SU N)} (d : Lib.Haar.LawData μ) (f : (ι → SU N) → ℝ≥0∞) :
    ∫⁻ U, f U ∂μ ≤ ENNReal.ofReal d.A * ∫⁻ U, f U ∂HS.haar ι N :=
  (lintegral_mono' d.le_haar le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])

omit [DecidableEq ι] in
theorem lintegral_haar_le {μ : Measure (ι → SU N)} (d : Lib.Haar.LawData μ) (f : (ι → SU N) → ℝ≥0∞) :
    ∫⁻ U, f U ∂HS.haar ι N ≤ ENNReal.ofReal d.a⁻¹ * ∫⁻ U, f U ∂μ :=
  (lintegral_mono' d.haar_le le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])

/-- Part (d) of x.hsform. -/
theorem hodge_part (N : ℕ) : _root_.YMFlow.M2.HSForm.Hodge N := by
  intro ι _ _ μ w a A hprob ha hw hb hμ X G hXfd hext hG
  let d : Lib.Haar.LawData μ := ⟨w, a, A, ha, hw, hb, hμ⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hXh : MemLp X 2 (HS.haar ι N) := d.memLp_haar hXfd.2.1
  have hGh : MemLp G 2 (HS.haar ι N) := d.memLp_haar hG
  set T := ∫ U, HS.twoNormSq (G U) ∂HS.haar ι N
  have hT : 0 ≤ T := integral_nonneg fun U => Lib.Misc.twoNormSq_nonneg _
  set K := 2 / (N : ℝ) ^ 2 * T
  have hK : 0 ≤ K := by positivity
  have hA : 0 < A := d.hA
  have h1 : (⨅ (u : (ι → SU N) → ℝ) (_ : HS.IsSmooth u),
      ∫⁻ U, ENNReal.ofReal (HS.vNormSq (X U - HS.grad u U)) ∂μ) ≤ ENNReal.ofReal (A * K) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨u, hu, hle⟩ := Lib.Haar.hodge_haar hN hXh hext hGh (ε := ε / A) (by positivity)
    refine (iInf₂_le u hu).trans ?_
    have I : Integrable (fun U => HS.vNormSq (X U - HS.grad u U)) (HS.haar ι N) :=
      Lib.Haar.integrable_vNormSq (hXh.sub (Lib.Haar.memLp_of_continuous (Lib.Haar.continuous_grad hu) _ 2))
    calc ∫⁻ U, ENNReal.ofReal (HS.vNormSq (X U - HS.grad u U)) ∂μ
        ≤ ENNReal.ofReal A * ∫⁻ U, ENNReal.ofReal (HS.vNormSq (X U - HS.grad u U))
            ∂HS.haar ι N := lintegral_le_haar d _
      _ = ENNReal.ofReal A * ENNReal.ofReal (∫ U, HS.vNormSq (X U - HS.grad u U)
            ∂HS.haar ι N) := by
          rw [ofReal_integral_eq_lintegral_ofReal I
            (Eventually.of_forall fun U => Lib.Misc.vNormSq_nonneg _)]
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (K + ε / A) := by gcongr
      _ = ENNReal.ofReal (A * K) + ε := by
          rw [← ENNReal.ofReal_mul hA.le, mul_add, mul_div_cancel₀ _ hA.ne',
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_coe_nnreal]
  set L := ∫⁻ U, ENNReal.ofReal (HS.twoNormSq (G U)) ∂μ
  have h2 : ENNReal.ofReal T ≤ ENNReal.ofReal a⁻¹ * L := by
    rw [ofReal_integral_eq_lintegral_ofReal (Lib.Haar.integrable_twoNormSq hGh)
      (Eventually.of_forall fun U => Lib.Misc.twoNormSq_nonneg _)]
    exact lintegral_haar_le d _
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  calc ENNReal.ofReal (a * (N : ℝ) ^ 2) * (⨅ (u : (ι → SU N) → ℝ) (_ : HS.IsSmooth u),
        ∫⁻ U, ENNReal.ofReal (HS.vNormSq (X U - HS.grad u U)) ∂μ)
      ≤ ENNReal.ofReal (a * (N : ℝ) ^ 2) * ENNReal.ofReal (A * K) := by gcongr
    _ = ENNReal.ofReal (2 * A) * (ENNReal.ofReal a * ENNReal.ofReal T) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [K]
        field_simp
    _ ≤ ENNReal.ofReal (2 * A) * (ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * L)) := by gcongr
    _ = ENNReal.ofReal (2 * A) * L := by
        rw [← mul_assoc (ENNReal.ofReal a), ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
          ENNReal.ofReal_one, one_mul]

end YMFlow.M2.Proofs.HSForm
