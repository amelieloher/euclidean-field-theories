module

public import SigmaModel.Proofs.Spin.Contraction.AuxiliaryDerivative
public import SigmaModel.Proofs.Spin.Contraction.SourceDifferential
public import SigmaModel.Proofs.Spin.Contraction.TangentAgreement
public import SigmaModel.Proofs.Spin.Contraction.LiftedOutput
public import SigmaModel.Proofs.Spin.Contraction.RawPrediction

/-!
# The law and derivatives at a lifted output
L3439–L3456. Keep the same pole, coordinate mean and reduced potential
through the value and tangent derivative formulas for the predictor.
-/

@[expose] public section

namespace SigmaModel.SpinContraction

open Bg MeasureTheory

noncomputable section

/-- The data specifying a lifted prediction at one output point. -/
structure PredictionPoint (L r n : ℕ) [NeZero L] (S S' : Finset Lattice) where
  D : SpinAuxiliary L r n
  grid : StepGrid
  o : Lattice
  x : S
  Y : S'
  J : ℝ
  b' : ℝ
  hS : ∀ y : (spinAux L r).Grp 1, grid.index o + ((spinAux L r).per 1).lift y ∈ S'
  V : Config S' n

namespace PredictionPoint

variable {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
variable (P : PredictionPoint L r n S S')

def outLabel : (spinAux L r).Grp 1 → S' := liftedOutputLabel (P.grid.index P.o) P.hS
def inLabel (y : S) : (spinAux L r).Grp 0 := inputLabel P.grid P.o y.1
def output : Config ((spinAux L r).Grp 1) n := P.V ∘ P.outLabel
def pole : Sph n := P.output 0
def coords : FixedPoleOut L r n := fun j => P.D.coords P.output j.1 j.2
def mean : Src L r n := P.D.mean P.output
def covariance : Matrix ((spinAux L r).Grp 0 × Fin n) ((spinAux L r).Grp 0 × Fin n) ℝ :=
  spinCovCoords n P.D.ops.cov
def potential : Src L r n × FixedPoleOut L r n → ℝ := P.D.reducedPotential P.grid P.pole
def law : Measure (Src L r n) :=
  spinChartLaw P.covariance P.mean (fun z => P.potential (z, P.coords))
def q (z : Src L r n) : Config S n :=
  fun y => spinChartReadAmbient P.pole (spinNoise P.D.b) P.D.σ z (P.inLabel y)
def size (z : Src L r n) : ℝ := (spinSize P.x P.D.b P.J (P.q z)).toReal
def poleDist (z : Src L r n) : ℝ := ‖(P.q z P.x : Amb n) - P.pole‖
def outputSize : ℝ := (spinSize P.Y P.b' P.J P.V).toReal
def bad : Set (Src L r n) := {z |
  (∃ x : (spinAux L r).Grp 0, ‖(WithLp.toLp 2 fun j => z (x,j) : Amb n)‖ > P.D.σ ^ 18) ∨
  ¬ spinGood P.D.b 1 (P.q z)}
def dir (u : S' → Amb n) : FixedPoleOut L r n :=
  fun j => ((spinNoise P.D.b)⁻¹ • spinProj (P.pole : Amb n) (u (P.outLabel j.1))
    : Amb n) j.2
def translated (u : S' → Amb n) : Src L r n := coordinatePrediction P.D (P.dir u)
def vel (u : S' → Amb n) (z : Src L r n) (y : S) : Amb n :=
  siteReadoutVelocity P.pole (spinNoise P.D.b) P.D.σ z (P.translated u) (P.inLabel y)
def score (u : S' → Amb n) (z : Src L r n) : ℝ :=
  fderiv ℝ P.potential (z, P.coords) (P.translated u, P.dir u)

theorem pole_eq (hY : P.Y.1 = P.grid.index P.o) : P.pole = P.V P.Y :=
  congrArg P.V (liftedOutputLabel_zero (P.grid.index P.o) P.Y hY P.hS)

end PredictionPoint

/-- Differentiation and integration for the lifted predictor use the same law. -/
theorem lifted_predict_derivative {L r n l : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (A : ℕ → ℝ)
    (hn : 2 ≤ n) (hreg : P.grid.IsRegular A) (hb : 0 < P.D.b)
    (hσ : 0 < P.D.σ) (hg₀ : spinNoise P.D.b ≠ 0)
    (hclip : |spinNoise P.D.b| * (2 * P.D.σ ^ 20) ≤ 1 / 2)
    (U : In L r n → ℝ) (hU : ContDiff ℝ 1 U)
    (hUa : ∀ q, U (ambientConfig q) = P.D.action q)
    (F : (S → Amb n) → Tensor n l) (hF : ContDiff ℝ 1 F)
    (Q : (S' → Amb n) → Tensor n l)
    (hQ : DifferentiableAt ℝ Q (ambientConfig P.V))
    (hread : ∀ V, Q (ambientConfig V) = P.D.predictOn P.grid P.o P.Y F V)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u)
    (hY : P.Y.1 = P.grid.index P.o)
    (hV : ∀ y, 0 < inner ℝ (P.pole : Amb n) (P.output y : Amb n))
    (hw : ∀ y, ‖P.D.coords P.output y‖ < P.D.σ ^ 20)
    (hC : P.covariance.PosDef)
    (hW : ContDiff ℝ 1 P.potential)
    {B R : ℝ} (hR : ‖P.coords‖ < R)
    (hB : ∀ z v, ‖v‖ ≤ R → |P.potential (z,v)| + ‖fderiv ℝ P.potential (z,v)‖ ≤ B) :
    let F₀ := fun z => F (ambientConfig (P.q z))
    let d := fun z => fderiv ℝ F (ambientConfig (P.q z)) (P.vel u z)
    let cov := fun z => (P.score u z - ∫ y, P.score u y ∂P.law) • F₀ z
    IsProbabilityMeasure P.law ∧ Integrable (P.score u) P.law ∧
      Integrable F₀ P.law ∧ Integrable d P.law ∧ Integrable cov P.law ∧
      fderiv ℝ Q (ambientConfig P.V) u = (∫ z, d z ∂P.law) - ∫ z, cov z ∂P.law := by
  intro F₀ d cov
  let pull : In L r n →L[ℝ] (S → Amb n) :=
    ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (R := ℝ) (P.inLabel y)
  let push : (S' → Amb n) →L[ℝ] Out L r n :=
    ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (R := ℝ) (P.outLabel y)
  let F' := F ∘ pull
  have hF' : ContDiff ℝ 1 F' := hF.comp pull.contDiff
  obtain ⟨Q', hQ', hread'⟩ := raw_prediction_continuation P.D P.grid hn hreg hb P.pole hσ
    (hclip.trans_lt (by norm_num)) U hU hUa F' hF'
  have heq (V : Config S' n) : Q (ambientConfig V) = (Q' ∘ push) (ambientConfig V) := by
    rw [hread, predictOn_eq_lifted P.D P.grid P.o P.Y P.hS F V]
    change _ = Q' (ambientConfig (V ∘ P.outLabel))
    rw [hread']
    rfl
  have hmem : ambientConfig P.output ∈ nonzeroOutput :=
    fun y => norm_ne_zero_iff.mp (by simp [ambientConfig])
  have hdQ := (hQ'.contDiffAt (nonzeroOutput_open.mem_nhds hmem)).differentiableAt (by simp)
  change DifferentiableAt ℝ Q' (push (ambientConfig P.V)) at hdQ
  have hdQ' : DifferentiableAt ℝ (Q' ∘ push) (ambientConfig P.V) :=
    hdQ.comp _ push.differentiableAt
  have hD := tangent_differential_agreement P.V u (fun y => (hu y).1) Q
    (Q' ∘ push) hQ hdQ' heq
  rw [fderiv_comp (ambientConfig P.V) hdQ push.differentiableAt,
    ContinuousLinearMap.fderiv] at hD
  have hu₀ : push u 0 = 0 := by
    change u (P.outLabel 0) = 0
    rw [show P.outLabel 0 = P.Y from liftedOutputLabel_zero _ _ hY _]
    apply norm_eq_zero.mp
    have h := (hu P.Y).2
    simpa [euclNorm] using h
  have ht (y : (spinAux L r).Grp 1) :
      inner ℝ (P.output y : Amb n) (push u y) = 0 := (hu (P.outLabel y)).1
  obtain ⟨hprob, hsi, hFi, hdi, hcovi, hder⟩ :=
    auxiliary_predict_derivative P.D P.grid P.output (push u) hu₀ ht hσ hg₀ hclip hV hw
      F' hF' Q' hQ' hread' hC hW hR hB
  have hdiff (z : Src L r n) :
      fderiv ℝ (fun z => F' (ambientConfig (spinChartReadAmbient P.pole
        (spinNoise P.D.b) P.D.σ z))) z (P.translated u) = d z :=
    source_derivative_readout P.pole hσ hclip F hF P.inLabel z (P.translated u)
  change IsProbabilityMeasure P.law at hprob
  change Integrable (P.score u) P.law at hsi
  change Integrable F₀ P.law at hFi
  change Integrable cov P.law at hcovi
  change Integrable (fun z => fderiv ℝ (fun z => F' (ambientConfig (spinChartReadAmbient
    P.pole (spinNoise P.D.b) P.D.σ z))) z (P.translated u)) P.law at hdi
  simp only [hdiff] at hdi
  refine ⟨hprob, hsi, hFi, hdi, hcovi, ?_⟩
  rw [hD]
  change fderiv ℝ Q' (ambientConfig P.output) (push u) = _
  rw [hder]
  change (∫ z, fderiv ℝ (fun z => F' (ambientConfig (spinChartReadAmbient P.pole
    (spinNoise P.D.b) P.D.σ z))) z (P.translated u) ∂P.law) - ∫ z, cov z ∂P.law = _
  simp only [hdiff]

/-- The value at the same realized output is the source moment. -/
theorem lifted_predict_value {L r n l : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S')
    (hσ : 0 < P.D.σ) (hg₀ : spinNoise P.D.b ≠ 0)
    (hclip : |spinNoise P.D.b| * (2 * P.D.σ ^ 20) ≤ 1 / 2)
    (hV : ∀ y, 0 ≤ inner ℝ (P.pole : Amb n) (P.output y : Amb n))
    (hw : ∀ y, ‖P.D.coords P.output y‖ ≤ P.D.σ ^ 20)
    (F : (S → Amb n) → Tensor n l) :
    P.D.predictOn P.grid P.o P.Y F P.V =
      ∫ z, F (ambientConfig (P.q z)) ∂P.law := by
  rw [predictOn_eq_lifted P.D P.grid P.o P.Y P.hS F P.V]
  have hv := outputAt_of_coords P.D P.output hσ hg₀ (hclip.trans_lt (by norm_num)) hV hw
  change P.D.predict P.grid _ P.output = _
  rw [predict_with_reduced_potential P.D P.grid _ P.output P.pole P.coords hv]
  rfl

/-- The chart readout is continuous at each lifted input label. -/
theorem point_readout_continuous {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (hσ : 0 < P.D.σ)
    (hclip : |spinNoise P.D.b| * (2 * P.D.σ ^ 20) ≤ 1 / 2) (y : S) :
    Continuous (fun z => (P.q z y : Amb n)) := by
  have he : (fun z => (P.q z y : Amb n)) = fun z =>
      ambientChartReadout (spinNoise P.D.b) P.D.σ ((P.pole : Amb n), z) (P.inLabel y) :=
    funext fun z => congrFun (ambientChartReadout_agrees P.pole hσ
      (hclip.trans_lt (by norm_num)) z).symm (P.inLabel y)
  rw [he]
  exact (continuous_apply _).comp ((ambientChartReadout_smooth hσ
    (hclip.trans_lt (by norm_num))).continuous.comp (continuous_const.prodMk continuous_id))

end

end SigmaModel.SpinContraction
