module

public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.HS
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor13
import YMFlow.Lib.Taylor.Taylor15
import YMFlow.Lib.Taylor.Taylor18

/-!
# p.exactstep (Proposition 2.3, 02:153-189): the exact step

The bounds of `Ξ`, the transition density and its regularity, (e.outputdensity) and the smoothness of
`H_{m+1}` are in the helper `FlowStep` (from `Smooth` and `Density`); the second derivative of `H_{m+1}`
and the derivative of `E_V[G]` along `e^{tB}V` are in `Tilt`. Here they are combined with Lemma l.hs at the law
`μ_V` and `f = ∂_Bτ`: the link is `-𝖷_f`.
-/

public section

noncomputable section

open scoped Topology ContDiff
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.ExactStep

open YMFlow

variable {N : ℕ}

section Neg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem isWeakGrad_neg {u : (ι → SU N) → ℝ} {Y : (ι → SU N) → (ι → Lie N)}
    (h : HS.IsWeakGrad u Y) : HS.IsWeakGrad (-u) (-Y) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ a => ?_⟩
  have := h.2.2 φ hφ a
  simp only [Pi.neg_apply, inner_neg_left, neg_mul, integral_neg]
  rw [this]

omit [DecidableEq ι] in
private theorem gradPair_neg (F : (ι → SU N) → ℝ) [DecidableEq ι] (U : ι → SU N) (X : ι → Lie N) :
    HS.gradPair F U (-X) = -HS.gradPair F U X := by
  simp only [HS.gradPair, Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib]

private theorem isDivergence_neg {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)}
    {g g' : (ι → SU N) → ℝ} (h : HS.IsDivergence μ X g) (hg : ∀ U, g' U = -g U) :
    HS.IsDivergence μ (-X) g' := by
  obtain rfl : g' = -g := funext hg
  refine ⟨h.1.neg, h.2.1.neg, fun F hF => ?_⟩
  have := h.2.2 F hF
  simp only [Pi.neg_apply, gradPair_neg, mul_neg, integral_neg]
  rw [this]

end Neg

variable {ε : ℝ} {K : Construction N ε}

/-- The clauses of `Flow.TransRegular` for one step. -/
private theorem transRegular (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (hk : m < m + 1) :
    F.TransRegular m (m + 1) hm1 hk := by
  have h := Lib.Taylor.trans_step F m hm1 hk
  haveI := Lib.Misc.isProbabilityMeasure_law F m hm1.prev
  obtain ⟨C, _, hC⟩ := h.regτ.deriv_bounds
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by
    have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    exact this
  refine ⟨fun U V => h.pos U V, fun U => Lib.Taylor.isCk_of_contDiff fun V =>
      (h.regτ.smooth U V).of_le h2, fun V => ?_, C, fun V B =>
      ⟨h.regτ.measurable_vDeriv h.measτ V B, h.regτ.measurable_vHess h.measτ V B, fun U =>
        ⟨(Lib.Taylor.contDiff_curve (h.regτ.smooth U V) B).of_le h2,
          (hC U V B).1, (hC U V B).2⟩⟩⟩
  have hE := Lib.Misc.isEnergy_energyAt F m hm1.prev
  exact Lib.Taylor.isLaw_tilt h hE.1 hE.2 V

/-- (e.outputdensity) 02:160. -/
private theorem outputDensity (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (hk : m < m + 1)
    (V : F.Coarse m) : Real.exp (-F.energyAt (m + 1) hm1 V) =
      Lib.Taylor.cst F m * ∫ U, Real.exp (-F.energyAt m hm1.prev U) * F.Xi m hm1 U V
        ∂(haarField (F.side m)) := by
  haveI := Lib.Misc.isProbabilityMeasure_law F m hm1.prev
  have hE := Lib.Misc.isEnergy_energyAt F m hm1.prev
  have hm : Measurable fun U => Real.exp (-F.energyAt m hm1.prev U) :=
    Real.measurable_exp.comp hE.1.measurable.neg
  rw [Lib.Taylor.energy_ZZ F m hm1 hk V]
  unfold Lib.Taylor.ZZ
  simp only [Lib.Taylor.transDens_eq]
  rw [integral_const_mul, hE.2, Lib.Taylor.integral_tilt_aux hm fun U => (Real.exp_pos _).le]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.HSBound.Stmt N) → (_root_.YMFlow.M2.HSForm.Stmt N) →
      _root_.YMFlow.M2.ExactStep.Stmt N ε K := by
  intro N ε K hB _ F m hm1 hk hm
  have h := Lib.Taylor.trans_step F m hm1 hk
  haveI := Lib.Misc.isProbabilityMeasure_law F m hm1.prev
  have hreg := Lib.Taylor.regFam_energy F m hm1
  have hTR := transRegular F m hm1 hk
  refine ⟨Lib.Taylor.Xi_bounds F m hm1, ⟨Lib.Taylor.cst F m, Lib.Taylor.cst_pos F m, outputDensity F m hm1 hk⟩, hTR,
    fun U => Lib.Taylor.isCk_of_contDiff (h.regτ.smooth U), fun j => h.regτ.bound j,
    Lib.Taylor.isCk_of_contDiff (hreg.smooth ()), fun V B => ?_, fun V B => ?_⟩
  · haveI := h.isProb (ν := F.law m hm1.prev) V
    obtain ⟨Xf, -, -, -, -, -, -, -, -, hmin, -⟩ :=
      hB (Link (Torus (F.side m))) (Lib.Taylor.tilt (F.law m hm1.prev) (F.transDens m (m + 1) hm1 hk) V)
        (hTR.2.2.1 V) _ (h.memLp_score V B)
    have key := h.vHess_energy V B (Lib.Taylor.energy_ZZ F m hm1 hk) (hreg.smooth () V)
    rw [sub_eq_add_neg, ← hmin] at key
    exact key
  · intro μV score
    haveI : IsProbabilityMeasure μV := h.isProb (ν := F.law m hm1.prev) V
    obtain ⟨Xf, ⟨u, hu, hgrad⟩, -, hdiv, -, -, -, -, -, -, hJ, huniq, hcov, -⟩ :=
      hB (Link (Torus (F.side m))) μV (hTR.2.2.1 V) score (h.memLp_score V B)
    refine ⟨-Xf, hJ, huniq, ⟨-u, hu.neg, isWeakGrad_neg hgrad⟩,
      isDivergence_neg hdiv fun U => by ring, fun G Y hG hGY hY => ?_⟩
    have hd := h.hasDerivAt_tilt V B (hG.integrable one_le_two)
    refine hd.congr_deriv ?_
    have hc := hcov G Y hG hGY hY
    simp only [Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib, integral_neg]
    rw [← hc]
    rfl

end YMFlow.M2.Proofs.ExactStep
