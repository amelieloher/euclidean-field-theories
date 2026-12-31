module

public import KPZ.Proofs.Sec09a.PrescribedEnds.Crossing
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Means of the independent buffers

The outer heights in the proof of Lemma 9.6 use the independent noise. For fixed
endpoints, their laws depend only on the buffer duration. Fubini gives the same
mean when the endpoints are chosen by the sampled path.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure B} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {ξ' : NoiseSpace ⊤ → B → ℝ}
  {η : Mollifier} {d v : ℝ}

/-- The height on any piece whose active times are outside the central slab
uses only the fresh component. -/
public theorem ae_crossing_buffer (i : ℕ) {a b u s t : ℝ} (m : EndIndices)
    (hd : 0 < d) (hv : 0 ≤ v) (hst : s + 2 ≤ t)
    (hξ : IsRegularWhiteNoise ⊤ ξ μ) (hξ' : IsRegularWhiteNoise ⊤ ξ' P)
    (hout : Icc (s + 1) (t - 1) ×ˢ (univ : Set Plane) ⊆ (timeSlab u (u + (b - a)))ᶜ) :
    ∀ᵐ p ∂(μ.prod P), ∀ x y, twoEndedHeight η d v (crossingSplice i a b u ξ ξ' m) s t x y p =
      coordinateHeight η d v ⊤ s t x y (noiseConfig ξ' p.2) := by
  let R := timeSlab u (u + (b - a))
  let χ : NoiseSpace ⊤ → (Ω × B) → ℝ := fun h p =>
    mapNoise (l' := ⊤) (crossingMap i a b u m) 1 ξ h p.1
  let χ' : NoiseSpace ⊤ → (Ω × B) → ℝ := fun h p => ξ' h p.2
  have hχ : IsRegularWhiteNoise ⊤ χ (μ.prod P) :=
    (white_shear (crossing_preserving i a b u m) hξ).comp_measurePreserving measurePreserving_fst
  have hχ' : IsRegularWhiteNoise ⊤ χ' (μ.prod P) := hξ'.comp_measurePreserving measurePreserving_snd
  have hs : ∀ f : NoiseSpace ⊤, (∀ᵐ p ∂spaceTimeMeasure ⊤, p ∉ Rᶜ → f p = 0) →
      crossingSplice i a b u ξ ξ' m f =ᵐ[μ.prod P] χ' f :=
    fun _ hf => ae_resample_eq_right (χ' := χ') hχ.toIsWhiteNoise (measurable_timeSlab _ _) hf
  have he := ae_height_eq_of_supported (η := η) hd hv le_top hst
    (regular_crossingSplice i a b u m hξ hξ').toIsWhiteNoise hχ'.toIsWhiteNoise hout hs
  have hc := ae_coordinateHeight η hd hv le_top hst hχ'.toIsWhiteNoise
  filter_upwards [he, hc] with p hp hc x y
  exact (hp x y).trans (hc x y).symm

private theorem fixed_height_law {s t : ℝ} (hst : s + 2 ≤ t) (hd : 0 < d) (hv : 0 ≤ v)
    (hξ' : IsWhiteNoise ⊤ ξ' P) (x y : Plane) :
    P.map (twoEndedHeight η d v ξ' s t x y) = P.map (twoEndedHeight η d v ξ' 0 (t - s) 0 0) := by
  let α : Plane := (t - s)⁻¹ • (y - x)
  have ht : 0 + 2 ≤ t - s := by linarith
  have hα : (t - s) • α = y - x := by
    simp only [α, smul_smul, mul_inv_cancel₀ (by linarith : t - s ≠ 0), one_smul]
  have h := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top B P ξ' hξ' x α s 1
    (fun _ => 0) (fun _ => t - s) (fun _ => 0) (fun _ => 0) (fun _ => ht)).1
  have hl : x + (y - x) = y := by abel
  simp only [zero_add, zero_smul, add_zero, sub_add_cancel, hα, hl] at h
  have hm : Measurable (fun ω (j : Fin 1) => twoEndedHeight η d v ξ' s t x y ω) :=
    Measurable.of_eval fun _ =>
      (Foundations.twoEndedConvex η d v ⊤ hd hv le_top B P ξ' hξ' s t hst).2.1 x y
  have hm' : Measurable (fun ω (j : Fin 1) => twoEndedHeight η d v ξ' 0 (t - s) 0 0 ω) :=
    Measurable.of_eval fun _ =>
      (Foundations.twoEndedConvex η d v ⊤ hd hv le_top B P ξ' hξ' 0 (t - s) ht).2.1 0 0
  have he := congrArg (Measure.map fun f : Fin 1 → ℝ => f 0) h
  rwa [Measure.map_map (measurable_pi_apply 0) hm, Measure.map_map (measurable_pi_apply 0) hm'] at he

/-- The expected height of a fresh buffer is independent of the sampled pair of endpoints. -/
public theorem integral_coordinateBuffer {s t : ℝ} (hst : s + 2 ≤ t)
    (hd : 0 < d) (hv : 0 ≤ v) (hξ' : IsRegularWhiteNoise ⊤ ξ' P)
    {x y : Ω → Plane} (hx : Measurable x) (hy : Measurable y) :
    let F (p : Ω × B) := coordinateHeight η d v ⊤ s t (x p.1) (y p.1) (noiseConfig ξ' p.2)
    Integrable F (μ.prod P) ∧ (∫ p, F p ∂(μ.prod P)) = meanHeight η d v P ξ' (t - s) := by
  let F (p : Ω × B) := coordinateHeight η d v ⊤ s t (x p.1) (y p.1) (noiseConfig ξ' p.2)
  change Integrable F (μ.prod P) ∧ _
  let f := twoEndedHeight η d v ξ' 0 (t - s) 0 0
  have ht : 0 + 2 ≤ t - s := by linarith
  have hf : Measurable f :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top B P ξ' hξ'.toIsWhiteNoise 0 (t - s) ht).2.1 0 0
  have hi : Integrable f P := (Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top B P ξ'
    hξ'.toIsWhiteNoise 0 (t - s) ht 0 0 1 (by simp)).integrable le_rfl
  have hF : Measurable F := (measurable_coordinateHeight η hd hv (by simp : (0 : ℝ≥0∞) < ⊤)).comp
    (((hx.comp measurable_fst).prodMk (hy.comp measurable_fst)).prodMk
      ((measurable_config hξ'.measurable_uncurry).comp measurable_snd))
  have hlaw (ω : Ω) : P.map (fun b => F (ω, b)) = P.map f := by
    have h := (ae_coordinateHeight η hd hv le_top hst hξ'.toIsWhiteNoise).mono
      (fun p hp => hp (x ω) (y ω))
    exact (Measure.map_congr h).trans (fixed_height_law (η := η) hst hd hv hξ'.toIsWhiteNoise _ _)
  have hsec (ω : Ω) (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ b, g (F (ω, b)) ∂P) = ∫ b, g (f b) ∂P := by
    have hm : Measurable (fun b => F (ω, b)) := hF.comp measurable_prodMk_left
    calc
      _ = ∫ z, g z ∂P.map (fun b => F (ω, b)) :=
        (integral_map hm.aemeasurable hg.aestronglyMeasurable).symm
      _ = _ := by rw [hlaw ω, integral_map hf.aemeasurable hg.aestronglyMeasurable]
  have hInt : Integrable F (μ.prod P) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · apply Eventually.of_forall
      intro ω
      have hh := (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable
        hf.aemeasurable).2 hi
      rw [← hlaw ω] at hh
      exact (integrable_map_measure measurable_id.aestronglyMeasurable
        (hF.comp measurable_prodMk_left).aemeasurable).1 hh
    · have h : (fun ω => ∫ b, ‖F (ω, b)‖ ∂P) = fun _ => ∫ b, ‖f b‖ ∂P :=
        funext fun ω => hsec ω norm continuous_norm.measurable
      rw [h]
      exact integrable_const _
  refine ⟨hInt, ?_⟩
  rw [integral_prod _ hInt]
  have hmean : (fun ω => ∫ b, F (ω, b) ∂P) = fun _ => ∫ b, f b ∂P :=
    funext fun ω => hsec ω id measurable_id
  rw [hmean, integral_const, probReal_univ, one_smul]
  rfl

end KPZ.PrescribedEnds
