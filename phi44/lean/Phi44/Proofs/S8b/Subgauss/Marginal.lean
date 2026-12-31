module

public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Marginalization of the probability kernels in paper lines 2486–2488. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs.Subgauss

private theorem tilted_measurable {Y X : Type*} [MeasurableSpace Y] [Fintype X]
    {V : Y → (X → ℝ) → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun y => (volume : Measure (X → ℝ)).tilted (V y)) := by
  let Z (y : Y) := ∫ x, Real.exp (V y x)
  have hZ : Measurable Z := hV.exp.stronglyMeasurable.integral_prod_right'.measurable
  let w (y : Y) (x : X → ℝ) := ENNReal.ofReal (Real.exp (V y x) / Z y)
  have hw : Measurable (Function.uncurry w) :=
    (hV.exp.div (hZ.comp measurable_fst)).ennreal_ofReal
  change Measurable (fun y => (volume : Measure (X → ℝ)).withDensity (w y))
  exact measurable_withDensity hw

public theorem conditional_measurable {b N : ℕ} [NeZero b] [NeZero N]
    {V : TorusField (b * N) → ℝ} (hV : Measurable V) :
    Measurable (conditionalLaw b V) := by
  unfold conditionalLaw gibbsLaw
  apply tilted_measurable
  unfold Function.uncurry conditionalPotential Matrix.mulVec dotProduct
  fun_prop

private theorem bind_eq_of_indicators {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {κ : Y → Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hκ : Measurable κ) (hp : ∀ y, IsProbabilityMeasure (κ y))
    (h : ∀ S : Set X, MeasurableSet S →
      (∫ x, S.indicator (1 : X → ℝ) x ∂μ) =
        ∫ y, ∫ x, S.indicator (1 : X → ℝ) x ∂κ y ∂ν) : ν.bind κ = μ := by
  let : IsProbabilityMeasure (ν.bind κ) :=
    isProbabilityMeasure_bind hκ.aemeasurable (Filter.Eventually.of_forall hp)
  ext S hS
  have hm : Measurable (fun y => κ y S) := (Measure.measurable_coe hS).comp hκ
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (ν.bind κ).real S = μ.real S
  rw [← integral_indicator_one (μ := μ) hS, h S hS]
  simp_rw [integral_indicator_one hS]
  rw [measureReal_def, Measure.bind_apply hS hκ.aemeasurable, ← integral_toReal hm.aemeasurable]
  · rfl
  · exact Filter.Eventually.of_forall fun y => by
      have := hp y
      exact measure_lt_top (κ y) S

/-- Average the posterior for a Gaussian block observation. -/
public theorem conditional_bind (hPost : ObservationPosterior.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    {V : TorusField (b * N) → ℝ} (hV : Measurable V)
    [IsProbabilityMeasure (gibbsLaw V)] :
    (((gibbsLaw V).prod (stdGaussianField (TorusSite N))).map
      (fun p => blockAvg b N *ᵥ p.1 + p.2)).bind (conditionalLaw b V) = gibbsLaw V := by
  let μ := gibbsLaw V
  let η := stdGaussianField (TorusSite N)
  let P := μ.prod η
  let obs (p : TorusField (b * N) × TorusField N) := blockAvg b N *ᵥ p.1 + p.2
  have ho : Measurable obs := by unfold obs Matrix.mulVec dotProduct; fun_prop
  let : IsProbabilityMeasure (P.map obs) := inferInstance
  have hfst : P.map Prod.fst = μ := by simp [P, Measure.map_fst_prod]
  have hsnd : P.map Prod.snd = η := by simp [P, Measure.map_snd_prod]
  have hind : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable).2 (by
      rw [hfst, hsnd]; exact Measure.map_id)
  have h := hPost (TorusSite (b * N)) (TorusSite N) _ P V (blockAvg b N)
    Prod.fst Prod.snd hV measurable_fst measurable_snd hind hfst hsnd
  apply bind_eq_of_indicators (conditional_measurable hV)
    (fun p => (h.2.1 p).isProbabilityMeasure)
  intro S hS
  let F : TorusField (b * N) → ℝ := S.indicator 1
  have hF : Measurable F := measurable_const.indicator hS
  have hFI : Integrable (fun p : TorusField (b * N) × TorusField N => F p.1) P :=
    ((integrable_const (1 : ℝ)).mono'
      (hF.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by by_cases hp : p.1 ∈ S <;> simp [F, hp]))
  let G (p : TorusField N) := ∫ x, F x ∂conditionalLaw b V p
  have hG : Measurable G := by
    have he (p : TorusField N) : G p = (conditionalLaw b V p).real S :=
      integral_indicator_one hS
    rw [funext he]
    change Measurable (fun p => ((conditionalLaw b V p) S).toReal)
    exact ((Measure.measurable_coe hS).comp (conditional_measurable hV)).ennreal_toReal
  have ha := (h.2.2.2.1 F hF hFI).2
  change P[(fun p => F p.1) | MeasurableSpace.comap obs inferInstance] =ᵐ[P] fun p => G (obs p) at ha
  change (∫ x, F x ∂μ) = ∫ y, G y ∂P.map obs
  rw [integral_map ho.aemeasurable hG.aestronglyMeasurable, ← integral_congr_ae ha]
  have hce : (∫ p, (P[(fun p => F p.1) | MeasurableSpace.comap obs inferInstance]) p ∂P) =
      ∫ p, F p.1 ∂P := integral_condExp ho.comap_le
  rw [hce]
  have he := integral_map (μ := P) (φ := Prod.fst) (f := F)
    measurable_fst.aemeasurable hF.aestronglyMeasurable
  rw [hfst] at he
  exact he

public theorem first_posterior_measurable {N : ℕ} [NeZero N] (mass g : ℝ) :
    Measurable (firstPosterior N mass g) := by
  unfold firstPosterior
  apply tilted_measurable
  unfold Function.uncurry
  fun_prop

/-- Average the first observation posterior to recover the spin measure. -/
public theorem first_posterior_bind {N : ℕ} [NeZero N] {mass g : ℝ} (hg : 0 < g) :
    (firstObservationLaw N mass g).bind (firstPosterior N mass g) = torusGibbs N mass g := by
  let μ := torusGibbs N mass g
  let ν := firstObservationLaw N mass g
  let κ := firstPosterior N mass g
  obtain ⟨hμ, hκ, hpost⟩ := firstObservationPosterior N mass g hg
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hμ
  let : IsProbabilityMeasure (noiseLaw N) := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure ν := by
    unfold ν firstObservationLaw
    infer_instance
  apply bind_eq_of_indicators (first_posterior_measurable mass g)
    (fun y => isProbabilityMeasure_tilted (hκ y))
  intro S hS
  let F (p : TorusField N × TorusField N) := S.indicator (1 : TorusField N → ℝ) p.1
  have hF : Measurable F := (measurable_const.indicator hS).comp measurable_fst
  have hFb : ∃ c : ℝ, ∀ p, |F p| ≤ c := ⟨1, fun p => by
    dsimp only [F]
    by_cases hp : p.1 ∈ S <;> simp [hp]⟩
  have h := hpost F hF hFb
  change (∫ p : TorusField N × TorusField N, S.indicator (1 : TorusField N → ℝ) p.1 ∂(μ.prod (noiseLaw N))) =
    ∫ y, ∫ x, S.indicator (1 : TorusField N → ℝ) x ∂κ y ∂ν at h
  rw [← integral_map (φ := Prod.fst) (f := S.indicator (1 : TorusField N → ℝ)) measurable_fst.aemeasurable
    (measurable_const.indicator hS).aestronglyMeasurable, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

end Phi44.Proofs.Subgauss
