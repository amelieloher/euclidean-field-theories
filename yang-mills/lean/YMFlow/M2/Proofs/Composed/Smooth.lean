module

public import YMFlow.Paper.Defs.HS
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor05

/-!
# Uniform smoothness in the exponential chart (p.exactstep, 02:186)

`Psi γ V = exp(-γ Σ_e ρ(V_e))`; the derivatives of `a ↦ Psi γ (e^a V)` are jointly continuous in
`(a, V)`, so they are bounded for `a` in a ball, uniformly in `V` (`SU(N)^ι` is compact). Hence the averages
`Gabs P γ W` are smooth, with bounds which depend neither on `P` nor on `W`. `RegFam` is the class of the
families of functions of the field which are smooth in the chart with derivatives at `0` of every order
bounded uniformly; it is closed under `-log` for families between two positive constants.
The first lemmas are copied from the helper `Chart` of x.hsform.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.Composed

open YMFlow

variable {N : ℕ}

variable {ι : Type}

variable [Fintype ι]

/-! ## The weight `Psi` -/

/-! ## The averages `Gabs` -/

theorem Psi_param {Z : Type} [MeasurableSpace Z] (P : Measure Z) [IsFiniteMeasure P] (γ : ℝ)
    {W : Z → ι → SU N} (hW : Measurable W) (R : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun a => ∫ z, Lib.Taylor.Psi γ (HS.expMul a (W z)) ∂P) (Metric.ball 0 R) ∧
      ∀ a ∈ Metric.ball (0 : ι → Lie N) R, ∀ k ≤ n,
        iteratedFDeriv ℝ k (fun a => ∫ z, Lib.Taylor.Psi γ (HS.expMul a (W z)) ∂P) a =
          ∫ z, iteratedFDeriv ℝ k (fun x => Lib.Taylor.Psi γ (HS.expMul x (W z))) a ∂P := by
  refine Lib.Taylor.param_contDiff (ι → Lie N) P (Metric.ball 0 R) Metric.isOpen_ball n ℝ
    (fun a z => Lib.Taylor.Psi γ (HS.expMul a (W z))) (fun z => Lib.Taylor.contDiff_Psi γ _) ?_ ?_
  · intro k _ a _
    exact Lib.Taylor.measurable_iteratedFDeriv_Psi P γ hW k a
  · intro k _
    obtain ⟨B, hB⟩ := Lib.Taylor.exists_bound_Psi N ι γ R k
    exact ⟨B, fun z a ha => hB a (le_of_lt (by simpa using ha)) _⟩

theorem Gabs_param {Z : Type} [MeasurableSpace Z] (P : Measure Z) [IsFiniteMeasure P] (γ : ℝ)
    {W : Z → ι → SU N} (hW : Measurable W) (V : ι → SU N) (R : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun a => Lib.Haar.Gabs P γ W (HS.expMul a V)) (Metric.ball 0 R) ∧
      ∀ a ∈ Metric.ball (0 : ι → Lie N) R, ∀ k ≤ n,
        iteratedFDeriv ℝ k (fun a => Lib.Haar.Gabs P γ W (HS.expMul a V)) a =
          ∫ z, iteratedFDeriv ℝ k (fun x => Lib.Taylor.Psi γ (HS.expMul x (fun e => V e * W z e))) a ∂P := by
  have hV : Measurable fun z => fun e => V e * W z e :=
    measurable_pi_lambda _ fun e => measurable_const.mul ((measurable_pi_apply e).comp hW)
  have e : (fun a => Lib.Haar.Gabs P γ W (HS.expMul a V)) =
      fun a => ∫ z, Lib.Taylor.Psi γ (HS.expMul a (fun e => V e * W z e)) ∂P :=
    funext fun a => Lib.Taylor.Gabs_expMul P γ W a V
  rw [e]
  exact Psi_param P γ hV R n

theorem contDiff_Gabs {Z : Type} [MeasurableSpace Z] (P : Measure Z) [IsFiniteMeasure P] (γ : ℝ)
    {W : Z → ι → SU N} (hW : Measurable W) (V : ι → SU N) :
    ContDiff ℝ ∞ (fun a : ι → Lie N => Lib.Haar.Gabs P γ W (HS.expMul a V)) := by
  refine contDiff_infty.2 fun n => contDiff_iff_contDiffAt.2 fun a => ?_
  exact (Gabs_param P γ hW V (‖a‖ + 1) n).1.contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simp))

/-! ## Regular families -/

/-- The same for a family of finite measures of bounded mass. -/
theorem regFam_Gabs_fin {X Z : Type} [MeasurableSpace Z] (P : X → Measure Z)
    (hP : ∀ x, IsFiniteMeasure (P x)) {M : ℝ} (hM : ∀ x, (P x).real Set.univ ≤ M) (γ : ℝ)
    {W : Z → ι → SU N} (hW : Measurable W) : Lib.Taylor.RegFam fun (x : X) V => Lib.Haar.Gabs (P x) γ W V := by
  refine ⟨fun x V => by haveI := hP x; exact contDiff_Gabs (P x) γ hW V, fun k => ?_⟩
  obtain ⟨B, hB⟩ := Lib.Taylor.exists_bound_Psi N ι γ 0 k
  refine ⟨|B| * M, fun x V => ?_⟩
  haveI := hP x
  rw [(Gabs_param (P x) γ hW V 1 k).2 0 (by simp) k le_rfl]
  refine (norm_integral_le_of_norm_le_const (μ := P x) (C := |B|)
    (Eventually.of_forall fun z => (hB 0 (by simp) _).trans (le_abs_self B))).trans ?_
  exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)

end YMFlow.M2.Proofs.Composed
