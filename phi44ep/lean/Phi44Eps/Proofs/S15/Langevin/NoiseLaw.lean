module

public import Phi44Eps.Defs.P1b.Langevin
public import Mathlib.Probability.ProductMeasure
import Phi44Eps.Proofs.Foundations.Noise.Brownian
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The law of the noise is unique

The paths of a white noise on a countable set `X` are, up to a null set, a measurable function of the sample, and their law on `X → [0,∞) → ℝ` is the product of the law of one
Brownian motion (paper `paper/phi44eps.tex`, line 357). So the law of the pair of the initial field and the noise is the same on every probability space. This is the part of the
theorem of Yamada and Watanabe (line 5711) which is needed here.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps.Proofs.TorusLimit

variable {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The path of a Brownian motion is an almost everywhere measurable function of the sample. -/
private theorem aemeasurable_brownianPath {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) : AEMeasurable (fun ω t => B t ω) P := by
  classical
  let G : Ω → C(ℝ≥0, ℝ) := fun ω => if h : Continuous fun t => B t ω then ⟨_, h⟩ else 0
  have hG : ∀ᵐ ω ∂P, ∀ t, G ω t = B t ω := by
    filter_upwards [hB.cont] with ω hω t
    simp only [G, hω, ↓reduceDIte, ContinuousMap.coe_mk]
  have hGm : AEMeasurable G P := by
    refine NullMeasurable.aemeasurable ((ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω P)).2 fun t => ?_)
    exact ((hB.aemeasurable t).congr (by filter_upwards [hG] with ω hω using (hω t).symm)).nullMeasurable
  have hc : Measurable fun (u : C(ℝ≥0, ℝ)) (t : ℝ≥0) => u t := Measurable.of_eval ContinuousMap.measurable_eval
  refine (hc.comp_aemeasurable hGm).congr ?_
  filter_upwards [hG] with ω hω using funext hω

/-- The noise has the same law on every probability space. -/
theorem exists_noiseLaw : ∃ β : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure β ∧
    ∀ (X Ω : Type) [Countable X] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ), IsSiteNoise W P →
      HasLaw (noisePath W) (Measure.infinitePi fun _ : X => β) P := by
  obtain ⟨P₀, B₀, hP₀, hB₀, -, -⟩ := Noise.exists_continuousBrownian
  have hlim : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P →
      IsProjectiveLimit (P.map fun ω t => B t ω) BrownianReal.projectiveFamily := fun hB I => by
    rw [AEMeasurable.map_map_of_aemeasurable I.measurable_restrict.aemeasurable (aemeasurable_brownianPath hB)]
    exact (hB.hasLaw I).map_eq
  have hβ := aemeasurable_brownianPath hB₀
  refine ⟨P₀.map fun ω t => B₀ t ω, (Measure.isProbabilityMeasure_map_iff hβ).2 hP₀, fun X Ω _ _ P _ W hW => ?_⟩
  have h1 : ∀ x, HasLaw (fun ω t => W x t ω) (P₀.map fun ω t => B₀ t ω) P := fun x =>
    ⟨aemeasurable_brownianPath (hW.brownian x), (hlim (hW.brownian x)).unique (hlim hB₀)⟩
  have h2 : AEMeasurable (noisePath W) P := AEMeasurable.of_eval fun x => (h1 x).aemeasurable
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi h1 h2).1 hW.indep

theorem aemeasurable_noisePath {X Ω : Type} [Countable X] [MeasurableSpace Ω] {P : Measure Ω} {W : X → ℝ≥0 → Ω → ℝ} (hW : IsSiteNoise W P) :
    AEMeasurable (noisePath W) P :=
  AEMeasurable.of_eval fun x => aemeasurable_brownianPath (hW.brownian x)

/-- The pair of the initial field and the noise has a product law. -/
theorem hasLaw_data {X Ω : Type} [Countable X] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure (X → ℝ)} {W : X → ℝ≥0 → Ω → ℝ}
    {φ₀ : Ω → X → ℝ} (h : IsNoiseWithInitialField μ W φ₀ P) : HasLaw (fun ω => (φ₀ ω, noisePath W ω)) (μ.prod (P.map (noisePath W))) P := by
  have h1 := h.initial_law.aemeasurable
  have h2 := aemeasurable_noisePath h.noise
  exact ⟨h1.prodMk h2, by rw [(indepFun_iff_map_prod_eq_prod_map_map h1 h2).1 h.indep, h.initial_law.map_eq]⟩

/-- The noise at the sites `σ y`, for an injective map `σ`, is a noise. -/
theorem isSiteNoise_precomp {Y : Type*} {W : X → ℝ≥0 → Ω → ℝ} (hW : IsSiteNoise W P) {σ : Y → X} (hσ : Function.Injective σ) :
    IsSiteNoise (fun y => W (σ y)) P :=
  ⟨fun y => hW.brownian (σ y), hW.indep.precomp hσ⟩

end Phi44Eps.Proofs.TorusLimit
