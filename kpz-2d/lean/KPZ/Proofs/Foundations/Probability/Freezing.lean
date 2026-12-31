module

public import KPZ.Statements.Foundations.GeneralProbability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioning on an independent variable (freezing)

`Freezing.Stmt`. The statement extends the usual freezing lemma from bounded to nonnegative and
integrable integrands: the law of `(X, Y)` for independent `X, Y` is the product of the laws
(Mathlib), so Tonelli and Fubini apply; the statement is the case `X = id` read through the
σ-algebra `𝓗` (so `X : (Ω, mΩ) → (Ω, 𝓗)`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

private theorem lintegral_freeze {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y P) {φ : α × β → ℝ≥0∞}
    (hφ : Measurable φ) {A : Set α} (hA : MeasurableSet A) :
    ∫⁻ ω in X ⁻¹' A, φ (X ω, Y ω) ∂P =
      ∫⁻ ω in X ⁻¹' A, ∫⁻ y, φ (X ω, y) ∂(P.map Y) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have hpre : (fun ω => (X ω, Y ω)) ⁻¹' (A ×ˢ Set.univ) = X ⁻¹' A := by
    ext; simp
  have h1 := setLIntegral_map (μ := P) (hA.prod MeasurableSet.univ) hφ hXY
  rw [hpre, hmap, ← Measure.restrict_univ (μ := P.map Y), ← Measure.prod_restrict,
    lintegral_prod _ hφ.aemeasurable] at h1
  rw [← h1]
  simp only [Measure.restrict_univ]
  have hg : Measurable fun x => ∫⁻ y, φ (x, y) ∂(P.map Y) := hφ.lintegral_prod_right'
  rw [setLIntegral_map hA hg hX]

private theorem integral_freeze {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y P) {φ : α × β → ℝ}
    (hφ : Measurable φ) (hi : Integrable (fun ω => φ (X ω, Y ω)) P) :
    Integrable (fun ω => ∫ y, φ (X ω, y) ∂(P.map Y)) P ∧
      ∀ A : Set α, MeasurableSet A →
        ∫ ω in X ⁻¹' A, φ (X ω, Y ω) ∂P = ∫ ω in X ⁻¹' A, ∫ y, φ (X ω, y) ∂(P.map Y) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have hprod : Integrable φ ((P.map X).prod (P.map Y)) := by
    rw [← hmap]
    exact (integrable_map_measure hφ.aestronglyMeasurable hXY.aemeasurable).2 hi
  have hg : Integrable (fun x => ∫ y, φ (x, y) ∂(P.map Y)) (P.map X) :=
    hprod.integral_prod_left
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable).1 hg, fun A hA => ?_⟩
  have hpre : (fun ω => (X ω, Y ω)) ⁻¹' (A ×ˢ Set.univ) = X ⁻¹' A := by
    ext; simp
  have h1 := setIntegral_map (μ := P) (hA.prod MeasurableSet.univ) hφ.aestronglyMeasurable
    hXY.aemeasurable
  rw [hpre, hmap, ← Measure.restrict_univ (μ := P.map Y), ← Measure.prod_restrict,
    integral_prod] at h1
  · rw [← h1]
    simp only [Measure.restrict_univ]
    rw [setIntegral_map hA hg.aestronglyMeasurable hX.aemeasurable]
  · rw [Measure.prod_restrict, Measure.restrict_univ]
    exact hprod.restrict

private theorem freezing_aux {Ω β : Type} {𝓗 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    [mβ : MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → β)
    (hY : Measurable Y) (h𝓗 : 𝓗 ≤ mΩ) (hind : Indep 𝓗 (mβ.comap Y) P) :
    (∀ φ : Ω × β → ℝ≥0∞, Measurable[𝓗.prod mβ] φ →
      ∀ A : Set Ω, MeasurableSet[𝓗] A →
        ∫⁻ ω in A, φ (ω, Y ω) ∂P = ∫⁻ ω in A, (∫⁻ y, φ (ω, y) ∂(P.map Y)) ∂P) ∧
    ∀ φ : Ω × β → ℝ, Measurable[𝓗.prod mβ] φ → Integrable (fun ω => φ (ω, Y ω)) P →
      condExp 𝓗 P (fun ω => φ (ω, Y ω)) =ᵐ[P] fun ω => ∫ y, φ (ω, y) ∂(P.map Y) := by
  have hid : @Measurable Ω Ω mΩ 𝓗 id := measurable_id'' h𝓗
  have hind' : @IndepFun Ω Ω β mΩ 𝓗 mβ id Y P := by
    rw [@IndepFun_iff_Indep Ω Ω β mΩ 𝓗 mβ id Y P]
    simpa only [MeasurableSpace.comap_id] using hind
  refine ⟨fun φ hφ A hA => ?_, fun φ hφ hi => ?_⟩
  · exact @lintegral_freeze Ω Ω β mΩ 𝓗 mβ P _ id Y hid hY hind' φ hφ A hA
  · obtain ⟨hint, hset⟩ := @integral_freeze Ω Ω β mΩ 𝓗 mβ P _ id Y hid hY hind' φ hφ hi
    have hgm : StronglyMeasurable[𝓗] fun ω => ∫ y, φ (ω, y) ∂(P.map Y) :=
      @StronglyMeasurable.integral_prod_right' Ω β ℝ 𝓗 mβ (P.map Y) _ _ _ _
        hφ.stronglyMeasurable
    exact (ae_eq_condExp_of_forall_setIntegral_eq h𝓗 hi (fun s _ _ => hint.integrableOn)
      (fun s hs _ => (hset s hs).symm) hgm.aestronglyMeasurable).symm

public theorem freezing : Freezing.Stmt := by
  intro Ω β mΩ mβ P _ Y hY ν hν 𝓗 h𝓗 hind
  subst hν
  exact freezing_aux P Y hY h𝓗 hind

end KPZ.Foundations
