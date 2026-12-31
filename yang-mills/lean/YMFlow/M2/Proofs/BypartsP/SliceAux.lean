module
public import YMFlow.M2.Proofs.BypartsP.Weight
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc20

/-!
# BypartsP, helper (adapted from M1 Byparts; `P_{e'}` is any continuous `P`): the integrands of one link

`Φ(U) = χ̂(U)(f(Â)⟪P_{e'}(Â, B), v⟫ - ⟪∂_{e'}f(Â), v⟫)` and the majorant
`G(U) = F_b C_χ 1{L₇ < |Â_{e'}| ≤ 2L₇} + F_b χ̂(U)(η + s C_L |∇(H - S)(U)_{e'}|)` (`f` is used through
`f(zeroTree A, B)`, which is `C¹`); their measurability and bounds, and `⟪∂_{e'}f(A_X), v⟫ = s ∂_vφ(X)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The integrand of one link. -/
def PhiI (g : Field (Torus (F.side m)) (Lie N) → ℝ) (P : Field (Torus (F.side m)) (Lie N) → Lie N)
    (e' : Link (Torus (F.side m))) (v : Lie N) (U : F.Fine m) : ℝ :=
  Lib.Misc.chiHat_Hessian S U * (g (Lib.Misc.Ahat S U) * inner ℝ (P (Lib.Misc.Ahat S U)) v -
    inner ℝ (coordGrad g (Lib.Misc.Ahat S U) e') v)

theorem measurable_PhiI (hc : LogRadius N c₁) (hχ : Continuous χ₀)
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N) (hP : Continuous P) (e' : Link (Torus (F.side m))) (v : Lie N) :
    Measurable (PhiI S g P e' v) := by
  have hA := Lib.Misc.measurable_Ahat hc S
  have h1 : Continuous fun A => g A * inner ℝ (P A) v :=
    hg.continuous.mul (hP.inner continuous_const)
  have h2 : Measurable fun A => inner ℝ (coordGrad g A e') v :=
    (continuous_id.inner continuous_const).measurable.comp (Lib.Misc.measurable_coordGrad hg.continuous e')
  exact (Lib.Misc.measurable_chiHat hc hχ S).mul ((h1.measurable.comp hA).sub (h2.comp hA))

theorem PhiI_bdd (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N) (hP : Continuous P) (e' : Link (Torus (F.side m))) (v : Lie N) :
    ∃ M : ℝ, ∀ U, |PhiI S g P e' v U| ≤ M := by
  set Ks : Set (Field (Torus (F.side m)) (Lie N)) :=
    Set.univ.pi fun _ => closedBall (0 : Lie N) (2 * Lib.Misc.L7 S)
  have hK : IsCompact Ks := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcont : Continuous fun A => g A * inner ℝ (P A) v -
      inner ℝ (coordGrad g A e') v :=
    (hg.continuous.mul (hP.inner continuous_const)).sub
      ((Lib.Misc.continuous_coordGrad hg e').inner continuous_const)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, fun U => ?_⟩
  by_cases h0 : Lib.Misc.chiHat_Hessian S U = 0
  · simp [PhiI, h0]
  · have hmem : Lib.Misc.Ahat S U ∈ Ks := fun e _ => by
      rw [mem_closedBall_zero_iff]; exact (Lib.Graphs.norm_Ahat_lt_of_chiHat S hχ hL h0 e).le
    have h1 := hM _ hmem
    rw [Real.norm_eq_abs] at h1
    unfold PhiI
    rw [abs_mul, abs_of_nonneg (Lib.Graphs.chiHat_nonneg S hχ U)]
    calc Lib.Misc.chiHat_Hessian S U * |g (Lib.Misc.Ahat S U) * inner ℝ (P (Lib.Misc.Ahat S U)) v -
          inner ℝ (coordGrad g (Lib.Misc.Ahat S U) e') v| ≤ 1 * max M 0 :=
          mul_le_mul (Lib.Graphs.chiHat_le_one S hχ U) (h1.trans (le_max_left _ _)) (abs_nonneg _)
            zero_le_one
      _ = max M 0 := one_mul _

end YMFlow.M2.Proofs.BypartsP
