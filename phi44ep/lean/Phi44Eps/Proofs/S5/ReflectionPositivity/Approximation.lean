module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Reflection positivity passes from bounded continuous functions to `L²`

For `paper/phi44eps.tex`, line 1073. Let the transformation `T` of `ℝ^X`, `X` countable, preserve the finite measure `μ`. If `∫ G · G∘T dμ ≥ 0` for the bounded continuous functions `G` of the
coordinates in a set `q`, then the same holds for all functions in `L²(μ)` of these coordinates (`integrable_and_nonneg_of_continuous`): the bounded continuous functions on `ℝ^q` are dense in `L²` of the
image of `μ`, and `f ↦ ⟨f, f∘T⟩` is continuous on `L²(μ)`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs.ReflectedLaws

/-- The form `⟨f, f∘T⟩` of a function in `L²`, as an inner product. -/
private theorem inner_toLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    inner ℝ (Lp.compMeasurePreserving T hT (hf.toLp f)) (hf.toLp f) = ∫ φ, f φ * f (T φ) ∂μ := by
  rw [Lp.toLp_compMeasurePreserving, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, (hf.comp_measurePreserving hT).coeFn_toLp] with φ h1 h2
  rw [h1, h2]
  rfl

theorem integrable_and_nonneg_of_continuous {X : Type*} [Countable X] {q : X → Prop} {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] {T : (X → ℝ) → X → ℝ}
    (hT : MeasurePreserving T μ μ)
    (hpos : ∀ G : (X → ℝ) →ᵇ ℝ, (∀ φ φ' : X → ℝ, (∀ x, q x → φ x = φ' x) → G φ = G φ') → 0 ≤ ∫ φ, G φ * G (T φ) ∂μ)
    {F : (X → ℝ) → ℝ} (hF : Measurable F) (hdep : ∀ φ φ' : X → ℝ, (∀ x, q x → φ x = φ' x) → F φ = F φ') (hL : MemLp F 2 μ) :
    Integrable (fun φ => F φ * F (T φ)) μ ∧ 0 ≤ ∫ φ, F φ * F (T φ) ∂μ := by
  classical
  refine ⟨hL.integrable_mul (hL.comp_measurePreserving hT), ?_⟩
  -- `F` as a function on `ℝ^q`
  let r : (X → ℝ) → {x // q x} → ℝ := fun φ x => φ x
  let j : ({x // q x} → ℝ) → X → ℝ := fun z x => if h : q x then z ⟨x, h⟩ else 0
  have hr : Measurable r := by fun_prop
  have hj : Measurable j := by
    refine Measurable.of_eval fun x => ?_
    by_cases h : q x
    · simp only [j, h, dite_true]; fun_prop
    · simp only [j, h, dite_false]; fun_prop
  have hFr (φ : X → ℝ) : F (j (r φ)) = F φ := hdep _ _ fun x hx => by simp [j, r, hx]
  have hL' : MemLp (F ∘ j) 2 (μ.map r) := by
    rw [memLp_map_measure_iff (hF.comp hj).aestronglyMeasurable hr.aemeasurable]
    exact hL.congr_norm ((hF.comp hj).comp hr).aestronglyMeasurable (.of_forall fun φ => by simp [Function.comp_def, hFr])
  -- bounded continuous approximations
  have happ (n : ℕ) : ∃ G : (X → ℝ) →ᵇ ℝ, (∀ φ φ' : X → ℝ, (∀ x, q x → φ x = φ' x) → G φ = G φ') ∧ MemLp G 2 μ ∧
      eLpNorm (⇑G - F) 2 μ ≤ (n : ℝ≥0∞)⁻¹ := by
    obtain ⟨G, hG, hGL⟩ := hL'.exists_boundedContinuous_eLpNorm_sub_le (by simp) (ε := (n : ℝ≥0∞)⁻¹) (by simp)
    refine ⟨G.compContinuous ⟨r, by fun_prop⟩, fun φ φ' h => congrArg G (funext fun x => h x x.2), ?_, ?_⟩
    · exact (memLp_map_measure_iff G.continuous.measurable.aestronglyMeasurable hr.aemeasurable).1 hGL
    · rw [eLpNorm_map_measure ((hF.comp hj).sub G.continuous.measurable).aestronglyMeasurable hr.aemeasurable] at hG
      rw [eLpNorm_sub_comm]
      refine le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 μ) (funext fun φ => ?_)) hG
      simp only [Pi.sub_apply, Function.comp_apply, hFr]
      rfl
  choose G hGdep hGL hG using happ
  have hlim : Tendsto (fun n => (hGL n).toLp (G n)) atTop (𝓝 (hL.toLp F)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) hG
  have hc := (Lp.isometry_compMeasurePreserving (E := ℝ) (p := 2) hT).continuous
  have h := ((hc.tendsto _).comp hlim).inner (𝕜 := ℝ) hlim
  rw [inner_toLp hT hL] at h
  refine ge_of_tendsto' h fun n => ?_
  rw [Function.comp_apply, inner_toLp hT (hGL n)]
  exact hpos (G n) (hGdep n)

end Phi44Eps.Proofs.ReflectedLaws
