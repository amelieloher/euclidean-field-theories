module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.Taylor.Taylor12

/-!
# Conjugation invariance and `D¹a_X(1) = 0` (x.fielddensity, helper)

A gauge invariant function `G` of the links of `Y` is invariant under the constant gauge transformations, and
`V exp(b) V⁻¹ = exp(Ad_V b)`; so the derivative forms `D^lG(1)` are invariant under `Ad_V` on all arguments
(`derivForm_adSU`), and for `l = 1` the functional `Y ↦ DG(1)[Y at e]` is an `Ad`-invariant linear functional of
`𝔰𝔲(N)`, hence `0` (`derivForm_one_eq_zero`). Copied from M1 (which a proof of M2 may not import):
`KForm/Term.lean` (`derivForm_apply`, `adL`, `adPi`, `chart_adPi`, `derivX_adPi`, `derivForm_adSU`),
`Commutant.lean` (an `Ad`-invariant linear functional of `𝔰𝔲(N)` is zero: `invariant_functional`, with the lemmas
it uses) and `Lowest/Const.lean` (`chart_adSU`, `fderiv_single_eq_zero`, `derivForm_one_eq_zero`, with
`invariant_functional` in place of the hypothesis `Commutant.Stmt`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FieldDensity

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-! ### Conjugation -/

theorem adL_apply (V : SU N) (X : Lie N) : Lib.SUChart.adL V X = adSU V X := rfl

theorem fderiv_single_eq_zero (X : Finset (Link ℤ))
    (F : Field ℤ (SU N) → ℝ) (_hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hGI : GaugeInv F) (e : X) (Y : Lie N) :
    fderiv ℝ (chart F X 1) 0 (Pi.single e Y) = 0 := by
  set f := chart F X 1 with hf
  have hdiff : DifferentiableAt ℝ f 0 := by
    have h1 : ContDiffAt ℝ 1 f 0 := (hCk 1).of_le (by exact_mod_cast le_top)
    exact h1.differentiableAt (by simp)
  have hAV : ∀ V : SU N, (fderiv ℝ f 0).comp
      (ContinuousLinearMap.pi (fun e : X => (Lib.SUChart.adL V).comp (ContinuousLinearMap.proj e))) =
      fderiv ℝ f 0 := by
    intro V
    set AV : (X → Lie N) →L[ℝ] (X → Lie N) :=
      ContinuousLinearMap.pi (fun e : X => (Lib.SUChart.adL V).comp (ContinuousLinearMap.proj e)) with hAVdef
    have h1 : HasFDerivAt f (fderiv ℝ f 0) (AV 0) := by
      rw [map_zero]; exact hdiff.hasFDerivAt
    have h2 := h1.comp (0 : X → Lie N) AV.hasFDerivAt
    have h3 : (f ∘ AV) = f := by
      funext B
      exact Lib.SUChart.chart_adPi F hGI V X B
    rw [h3] at h2
    exact h2.unique hdiff.hasFDerivAt
  let ℓ : Lie N →ₗ[ℝ] ℝ :=
    ((fderiv ℝ f 0).comp (ContinuousLinearMap.single ℝ (fun _ : X => Lie N) e)).toLinearMap
  have hinv : ∀ (V : SU N) (Z : Lie N), ℓ (adSU V Z) = ℓ Z := by
    intro V Z
    have h := congrArg (fun L => L (Pi.single e Z)) (hAV V)
    simp only [ContinuousLinearMap.comp_apply] at h
    have h2 : (ContinuousLinearMap.pi (fun e : X => (Lib.SUChart.adL V).comp (ContinuousLinearMap.proj e)))
        (Pi.single e Z) = Pi.single e (adSU V Z) := by
      funext e'
      by_cases hee : e' = e
      · subst hee; simp [adL_apply]
      · simp [Pi.single_eq_of_ne hee]
    rw [h2] at h
    exact h
  have h0 := Lib.Misc.invariant_functional ℓ hinv
  have := congrArg (fun L => L Y) h0
  simpa [ℓ] using this

/-- `D¹F(1) = 0`. -/
theorem derivForm_one_eq_zero (X : Finset (Link ℤ))
    (F : Field ℤ (SU N) → ℝ) (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hGI : GaugeInv F) : derivForm F X 1 = 0 := by
  funext es
  by_cases h : ∀ i, es i ∈ X
  · ext Y
    rw [(@Lib.Taylor.derivForm_apply_mem _ F X _ es h)]
    show iteratedFDeriv ℝ 1 (chart F X 1) 0 _ = 0
    rw [iteratedFDeriv_one_apply]
    exact fderiv_single_eq_zero X F hDep hCk hGI _ _
  · exact (@Lib.Taylor.derivForm_of_not_mem _ F X _ es h)

end YMFlow.M2.Proofs.FieldDensity
