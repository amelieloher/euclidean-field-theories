module

public import YMFlow.M2.Proofs.LaplaceAsymp.GaussT
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Defs.Gauge
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Paper.Defs.S8
public import YMFlow.Lib.Haar.Haar01
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import YMFlow.M1.Defs.GaussPoly
public import Mathlib.MeasureTheory.Integral.Pi
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Laplace.Laplace04
import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.SUChart.SUChart09

/-!
# The integral over `𝒱_ε` in exponential coordinates of the free links

`∫_{𝒱_ε} F dU = ∫ 1_S(y) Π_{f ∉ 𝒯} J(X_f(y)) F(exp(emb y)) dy`, `S = {‖X_f‖ ≤ 2ε, |exp X_f| ≤ ε}`, for
`F` invariant under `U ↦ U^𝒯` on `𝒱_ε` and continuous in the exponential coordinates.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {ε : ℝ}

theorem extT_exp_coordE {b : ℕ} {L : ℕ+} (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    Lib.Resolvent.treeExt b L (fun f => expSU (Lib.SUChart.coordE (FreeT b L) N y f)) = expField (emb y) := by
  funext e
  by_cases he : inTreeT b e
  · simp [Lib.Resolvent.treeExt, emb, expField, he, Lib.SUChart.expSU_zero']
  · simp only [Lib.Resolvent.treeExt, emb, expField, he, dif_neg, not_false_eq_true, Lib.SUChart.coordE_apply]

/-- The region of the exponential coordinates. -/
def regionS (b : ℕ) (L : ℕ+) (N : ℕ) (ε' : ℝ) : Set (EuclideanSpace ℝ (FreeT b L × LieIdx N)) :=
  {y | ∀ f, ‖Lib.SUChart.coordE (FreeT b L) N y f‖ ≤ 2 * ε' ∧ absSU (expSU (Lib.SUChart.coordE (FreeT b L) N y f)) ≤ ε'}

theorem integral_regionV_chart (K : Construction N ε) (Lc : ℕ+) (H : HaarChart N) {ε' : ℝ}
    (hε : 0 < ε') (hr : 2 * ε' < H.r)
    (hlog : ∀ V : SU N, absSU V ≤ ε' → ∃ X : Lie N, ‖X‖ ≤ 2 * ε' ∧ expSU X = V)
    (F : Field (Torus (K.fineSide Lc)) (SU N) → ℝ)
    (hF : ∀ U ∈ regionV K Lc ε', F (treeFix K U) = F U)
    (hcont : ContinuousOn (fun A : Field (Torus (K.fineSide Lc)) (Lie N) => F (expField A))
      {A | ∀ e, ‖A e‖ ≤ 2 * ε'}) :
    ∫ U in regionV K Lc ε', F U ∂(haarField (K.fineSide Lc)) =
      ∫ y, (regionS K.b (K.fineSide Lc) N ε').indicator (fun y =>
        (∏ f, H.J (Lib.SUChart.coordE _ N y f)) * F (expField (emb y))) y := by
  set Fr := FreeT K.b (K.fineSide Lc)
  set R' : Set (Fr → SU N) := {x | ∀ f, absSU (x f) ≤ ε'} with hR'
  have hR'c : IsClosed R' := by
    have : R' = ⋂ f, (fun x : Fr → SU N => absSU (x f)) ⁻¹' Iic ε' := by ext x; simp [hR']
    rw [this]
    exact isClosed_iInter fun f => isClosed_Iic.preimage (Lib.Misc.continuous_absSU.comp (continuous_apply f))
  obtain ⟨Lg, hLc, hLg⟩ := Lib.Laplace.continuousOn_logT H (b := K.b) (L := K.fineSide Lc) hε.le hr hlog
  have hFc : ContinuousOn (fun x => F (Lib.Resolvent.treeExt K.b (K.fineSide Lc) x)) R' := by
    have h1 : ContinuousOn ((fun A => F (expField A)) ∘ Lg) R' :=
      hcont.comp hLc fun x hx => (hLg x hx).1
    refine h1.congr fun x hx => ?_
    simp only [Function.comp_apply, (hLg x hx).2]
  have hm : AEStronglyMeasurable (R'.indicator fun x => F (Lib.Resolvent.treeExt K.b (K.fineSide Lc) x))
      (Measure.pi fun _ => haarSU N) :=
    (aestronglyMeasurable_indicator_iff hR'c.measurableSet).2
      (hFc.aestronglyMeasurable hR'c.measurableSet)
  rw [Lib.Critical.integral_regionV_fix K Lc hε.le F hF hm]
  have hsupp : ∀ x, x ∉ univ.pi (fun _ : Fr => expSU '' closedBall (0 : Lie N) (2 * ε')) →
      R'.indicator (fun x => F (Lib.Resolvent.treeExt K.b (K.fineSide Lc) x)) x = 0 := by
    intro x hx
    refine indicator_of_notMem (fun hxR => hx fun f _ => ?_) _
    obtain ⟨X, hX, hXe⟩ := hlog _ (hxR f)
    exact ⟨X, by simpa using hX, hXe⟩
  rw [Lib.SUChart.integral_pi_haar H hr Fr _ hm hsupp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  by_cases hy : y ∈ regionS K.b (K.fineSide Lc) N ε'
  · rw [indicator_of_mem hy, indicator_of_mem (show (fun f => expSU (Lib.SUChart.coordE Fr N y f)) ∈ R' from
      fun f => (hy f).2), extT_exp_coordE]
    congr 1
    exact Finset.prod_congr rfl fun f _ => indicator_of_mem (by simpa using (hy f).1) _
  · rw [indicator_of_notMem hy]
    rw [regionS, mem_setOf_eq] at hy
    push Not at hy
    obtain ⟨f, hf⟩ := hy
    by_cases hf1 : ‖Lib.SUChart.coordE Fr N y f‖ ≤ 2 * ε'
    · have hn : (fun f => expSU (Lib.SUChart.coordE Fr N y f)) ∉ R' := fun h =>
        (hf hf1).not_ge ((show ∀ f, absSU (expSU (Lib.SUChart.coordE Fr N y f)) ≤ ε' from h) f)
      exact mul_eq_zero_of_right _ (indicator_of_notMem hn _)
    · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ f) ?_) _
      exact indicator_of_notMem (by simpa using hf1) _

end YMFlow.M2.Proofs.LaplaceAsymp
