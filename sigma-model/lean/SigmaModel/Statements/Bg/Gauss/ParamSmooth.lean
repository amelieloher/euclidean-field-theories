module

public import SigmaModel.Statements.Bg.Gauss.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# b.param-smooth

p.exp.product/density and l.exp.weights differentiate after fixing physical tests and
dominating by Gaussian moments (L1507–1514, L1550–1551, L1655–1675).
l.step.contract/short and l.step.restore/moments differentiate at fixed sample and
good event (L1826–1869, L2026–2038). u.s1011.gauss-bounds and p.lift.one/construct
use arbitrary fixed order with time/Gaussian domination (L3958–3979, L4016–4020).
l.count.contract uses complex parameters and fixed supports, charts and Gaussian law
at L6973–6976. Take r = 1 for holomorphic differentiation.
u.model.level-smooth and x.s89.history use fixed finite products of probability area
(L332–338, L2721–2726). For the normalized expectations of p.spin.div/i (L3322–3326),
one can differentiate the numerator and the positive normalizer separately.
The lemma `hasFDerivAt_expect` supplies domination for a
normalized density with bounded score.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg

/-- Derivatives under a parameter integral in a common open neighborhood U. The
caller supplies measurable sections for each derivative (fixed masks and measurable
smooth factors in the applications). A single integrable nonnegative majorant for
orders 0 through r suffices. The result gives the integrated derivatives and the
constant-one jet bound. A fixed measurable event can be absorbed into μ by restriction.

Mathlib's one-derivative lemma is
`hasFDerivAt_integral_of_dominated_of_fderiv_le`. A first-order continuity
reference is the formalization of the four-dimensional model, `lean/Phi44/Proofs/S8b/FlowDiff/Integral.lean:
flowDiff_contDiffAt_integral`. -/
def ParametricIntegralJet.Stmt : Prop :=
  ∀ {𝕜 V W Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] [MeasurableSpace Ω]
    (μ : Measure Ω) (r : ℕ) (U : Set V) (F : V → Ω → W) (B : Ω → ℝ),
    IsOpen U → Integrable B μ →
    (∀ x ∈ U, ∀ j ≤ r, AEStronglyMeasurable (fun z => iteratedFDeriv 𝕜 j (F · z) x) μ) →
    (∀ᵐ z ∂μ, ContDiffOn 𝕜 r (F · z) U ∧
      ∀ y ∈ U, ∀ j ≤ r, ‖iteratedFDeriv 𝕜 j (F · z) y‖ ≤ B z) →
    letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
    letI (j : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap 𝕜 (fun _ : Fin j => V) W) :=
      NormedSpace.restrictScalars ℝ 𝕜 _
    let I := fun x => ∫ z, F x z ∂μ
    ContDiffOn 𝕜 r I U ∧
    ∀ x ∈ U,
      (∀ j ≤ r, Integrable (fun z => iteratedFDeriv 𝕜 j (F · z) x) μ ∧
        iteratedFDeriv 𝕜 j I x = ∫ z, iteratedFDeriv 𝕜 j (F · z) x ∂μ) ∧
      Integrable (fun z => jetNormOver 𝕜 r (F · z) x) μ ∧
      jetNormOver 𝕜 r I x ≤ ∫ z, jetNormOver 𝕜 r (F · z) x ∂μ

/-- In finite dimension the measurability premise of `ParametricIntegralJet` follows from that of
the sections. -/
def IteratedFDerivMeasurable.Stmt : Prop :=
  ∀ {𝕜 V W Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [MeasurableSpace Ω]
    (μ : Measure Ω) (r : ℕ) (U : Set V) (F : V → Ω → W),
    IsOpen U → (∀ x ∈ U, AEStronglyMeasurable (F x) μ) →
    (∀ᵐ z ∂μ, ContDiffOn 𝕜 r (F · z) U) →
    ∀ x ∈ U, ∀ j ≤ r, AEStronglyMeasurable (fun z => iteratedFDeriv 𝕜 j (F · z) x) μ

end SigmaModel.Bg
