module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Proofs.Sec09b.Grouping.Translation
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps

/-!
# Comparing abrupt and gradual translations in squared norm

The orthogonal projections and the common conditional expectation from Step 3 of the proof of
Lemma 9.24 give the estimates in Steps 1 and 3.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Grouping

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem integrable_sq {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Integrable (fun ω => X ω ^ 2) P := by
  exact (hX.integrable_mul hX).congr (.of_forall fun _ => (pow_two _).symm)

omit [IsProbabilityMeasure P] in
private theorem expand_sq_sub {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, (f ω - g ω) ^ 2 ∂P) =
      (∫ ω, f ω ^ 2 ∂P) + (∫ ω, g ω ^ 2 ∂P) - 2 * ∫ ω, f ω * g ω ∂P := by
  have ha : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) P := (integrable_sq hf).add (integrable_sq hg)
  have hh : Integrable (fun ω => 2 * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul 2
  calc
    _ = ∫ ω, (f ω ^ 2 + g ω ^ 2) - 2 * (f ω * g ω) ∂P :=
      integral_congr_ae (.of_forall fun _ => by ring)
    _ = _ := by
      rw [integral_sub ha hh, integral_add (integrable_sq hf) (integrable_sq hg), integral_const_mul]

private theorem residual_contract {M : MeasurableSpace Ω} (hM : M ≤ mΩ)
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, (X - P[X | M]) ω ^ 2 ∂P) ≤ ∫ ω, X ω ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hC : MemLp P[X | M] 2 P := hX.condExp one_le_two
  have hmul := condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
    (hX.integrable_mul hC) (hX.integrable one_le_two)
  have h := integral_congr_ae hmul
  rw [integral_condExp hM] at h
  change (∫ ω, X ω * P[X | M] ω ∂P) = ∫ ω, P[X | M] ω * P[X | M] ω ∂P at h
  simp only [← pow_two] at h
  simp only [Pi.sub_apply]
  rw [expand_sq_sub hX hC, h]
  linarith only [integral_nonneg (μ := P) (fun ω => sq_nonneg (P[X | M] ω))]

omit [IsProbabilityMeasure P] in
private theorem condExp_contract {M : MeasurableSpace Ω} {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, P[X | M] ω ^ 2 ∂P) ≤ ∫ ω, X ω ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have h : Integrable (fun ω => ‖X ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using integrable_sq hX
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (integral_norm_condExp_rpow_le (m := M) (by norm_num : (1 : ℝ) ≤ 2) h)

private theorem offSlab_translate_le (hξ : IsWhiteNoise ⊤ ξ P)
    {g : ℝ → Plane} (hg : Measurable g) (a b : ℝ) :
    offSlabSigma (translate g ξ) a b ≤ offSlabSigma ξ a b := by
  obtain ⟨hm, he⟩ := (spaceTimeMaps ⊤ (by simp)).1 0 g hg
  have hset : spaceTimeShift ⊤ 0 g ⁻¹' (timeSlab a b)ᶜ = (timeSlab a b)ᶜ := by
    ext z
    simp [spaceTimeShift, timeSlab]
  have h := (mapNoise_isWhiteNoise ⊤ ⊤ _ 1 hm (by norm_num) (by simpa using he)
    Ω P ξ hξ).2.2 (timeSlab a b)ᶜ
  rw [hset] at h
  exact h

/-- The off-slab sigma-field is invariant under every measurable time-dependent spatial shift. -/
public theorem offSlabSigma_translate (hξ : IsWhiteNoise ⊤ ξ P)
    {g : ℝ → Plane} (hg : Measurable g) (a b : ℝ) :
    offSlabSigma (translate g ξ) a b = offSlabSigma ξ a b := by
  refine le_antisymm (offSlab_translate_le hξ hg a b) ?_
  have h := offSlab_translate_le (translate_white hg hξ) hg.neg a b
  rwa [translate_inverse hg] at h

public theorem effect_memLp {η : Mollifier} {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ht : 2 ≤ t) (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ) :
    MemLp (slabEffect P ξ a b (twoEndedHeight η d v ξ 0 t 0 0)) 2 P := by
  have hF := Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ 0 t
    (by simpa only [zero_add] using ht) 0 0 2 (by norm_num)
  exact hF.sub (hF.condExp one_le_two)

omit [IsProbabilityMeasure P] in
public theorem energy_identity {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (he : (∫ ω, g ω ^ 2 ∂P) = ∫ ω, f ω ^ 2 ∂P) :
    (∫ ω, f ω ^ 2 ∂P) = (∫ ω, (f ω - g ω) ^ 2 ∂P) / 2 +
      ∫ ω, f ω * g ω ∂P := by
  linarith only [he, expand_sq_sub hf hg]

omit [IsProbabilityMeasure P] in
public theorem abrupt_sq_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (he : (∫ ω, g ω ^ 2 ∂P) = ∫ ω, f ω ^ 2 ∂P) :
    (∫ ω, (f ω - g ω) ^ 2 ∂P) / 2 ≤ 2 * ∫ ω, f ω ^ 2 ∂P := by
  have ha : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) P := (integrable_sq hf).add (integrable_sq hg)
  have he' : (∫ ω, (f ω - g ω) ^ 2 ∂P) ≤
      ∫ ω, 2 * (f ω ^ 2 + g ω ^ 2) ∂P := by
    refine integral_mono (integrable_sq (hf.sub hg)) (ha.const_mul 2) (fun ω => ?_)
    change (f ω - g ω) ^ 2 ≤ 2 * (f ω ^ 2 + g ω ^ 2)
    nlinarith only [sq_nonneg (f ω + g ω)]
  rw [integral_const_mul, integral_add (integrable_sq hf) (integrable_sq hg), he] at he'
  linarith only [he']

omit [IsProbabilityMeasure P] in
private theorem compare_squares {f g p q r : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hp : MemLp p 2 P)
    (hq : MemLp q 2 P) (hr : MemLp r 2 P)
    (he : f - g =ᵐ[P] p - q + r) :
    (∫ ω, (f ω - g ω) ^ 2 ∂P) / 2 ≤
      2 * ((∫ ω, p ω ^ 2 ∂P) + ∫ ω, q ω ^ 2 ∂P) + ∫ ω, r ω ^ 2 ∂P := by
  have h : (∫ ω, (f ω - g ω) ^ 2 ∂P) ≤
      ∫ ω, 4 * (p ω ^ 2 + q ω ^ 2) + 2 * r ω ^ 2 ∂P := by
    have h₁ : Integrable (fun ω => 4 * (p ω ^ 2 + q ω ^ 2)) P :=
      ((integrable_sq hp).add (integrable_sq hq)).const_mul 4
    have h₂ : Integrable (fun ω => 2 * r ω ^ 2) P := (integrable_sq hr).const_mul 2
    apply integral_mono_ae (integrable_sq (hf.sub hg)) (h₁.add h₂)
    filter_upwards [he] with ω hω
    change f ω - g ω = p ω - q ω + r ω at hω
    change (f ω - g ω) ^ 2 ≤ 4 * (p ω ^ 2 + q ω ^ 2) + 2 * r ω ^ 2
    rw [hω]
    nlinarith only [sq_nonneg (p ω + q ω), sq_nonneg ((p ω - q ω) - r ω)]
  have h₄ : Integrable (fun ω => 4 * (p ω ^ 2 + q ω ^ 2)) P :=
    ((integrable_sq hp).add (integrable_sq hq)).const_mul 4
  have h₂ : Integrable (fun ω => 2 * r ω ^ 2) P := (integrable_sq hr).const_mul 2
  rw [integral_add h₄ h₂, integral_const_mul,
    integral_add (integrable_sq hp) (integrable_sq hq), integral_const_mul] at h
  linarith only [h]

/-- Comparison with an auxiliary translation agreeing with the abrupt shift on the
retained times, as in Step 3 of the proof of Lemma 9.24. -/
public theorem compare_translations {η : Mollifier} {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ht : 2 ≤ t) (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ) (K : Set ℝ)
    {g g' : ℝ → Plane} (hg : Measurable g) (hg' : Measurable g') (hgg' : Set.EqOn g g' K) :
    let F := fun χ => twoEndedHeight η d v χ 0 t 0 0
    let D := fun χ => slabEffect P χ a b (F χ)
    (∫ ω, (D ξ ω - D (translate g ξ) ω) ^ 2 ∂P) / 2 ≤
      4 * (∫ ω, (D ξ ω - P[D ξ | noiseSigma ξ (K ×ˢ Set.univ)] ω) ^ 2 ∂P) +
      ∫ ω, (F ξ ω - F (translate g' ξ) ω) ^ 2 ∂P := by
  intro F D
  obtain ⟨V, _, hV, he⟩ := effect_transport (η := η) hd hv ht hξ a b
  have hF (χ) (hχ : IsWhiteNoise ⊤ χ P) : MemLp (F χ) 2 P :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P χ hχ 0 t
      (by simpa only [zero_add] using ht) 0 0 2 (by norm_num)
  have hfg := hF (translate g ξ) (translate_white hg hξ)
  have hfg' := hF (translate g' ξ) (translate_white hg' hξ)
  have hf := hF ξ hξ
  have hD (χ) (hχ : IsWhiteNoise ⊤ χ P) : MemLp (D χ) 2 P := effect_memLp hd hv ht hχ a b
  have hd0 := hD ξ hξ
  have hdg := hD (translate g ξ) (translate_white hg hξ)
  have hdg' := hD (translate g' ξ) (translate_white hg' hξ)
  have hproj := translate_condExp_agree hξ K hg hg' hgg' hV (he g hg) (he g' hg')
  have hm := offSlabSigma_translate hξ hg' a b
  have hdiff : D ξ - D (translate g' ξ) =ᵐ[P]
      (F ξ - F (translate g' ξ)) - P[F ξ - F (translate g' ξ) | offSlabSigma ξ a b] := by
    filter_upwards [condExp_sub (hf.integrable one_le_two) (hfg'.integrable one_le_two)
      (offSlabSigma ξ a b)] with ω hω
    simp only [D, slabEffect, integrateSlab, hm, Pi.sub_apply]
    rw [hω, Pi.sub_apply]
    ring
  let p := D ξ - P[D ξ | noiseSigma ξ (K ×ˢ Set.univ)]
  let q := D (translate g ξ) - P[D (translate g ξ) | noiseSigma ξ (K ×ˢ Set.univ)]
  let r := P[D ξ - D (translate g' ξ) | noiseSigma ξ (K ×ˢ Set.univ)]
  have heq : D ξ - D (translate g ξ) =ᵐ[P] p - q + r := by
    filter_upwards [hproj, condExp_sub (hd0.integrable one_le_two) (hdg'.integrable one_le_two)
      (noiseSigma ξ (K ×ˢ Set.univ))] with ω hω hω'
    simp only [p, q, r, Pi.sub_apply, Pi.add_apply]
    change P[D (translate g ξ) | noiseSigma ξ (K ×ˢ Set.univ)] ω =
      P[D (translate g' ξ) | noiseSigma ξ (K ×ˢ Set.univ)] ω at hω
    rw [hω, hω', Pi.sub_apply]
    ring
  have h₁ := compare_squares hd0 hdg (hd0.sub (hd0.condExp one_le_two))
    (hdg.sub (hdg.condExp one_le_two)) ((hd0.sub hdg').condExp one_le_two) heq
  have h₂ := (translate_effect_integrals (η := η) hd hv ht hξ hg a b K).2
  have h₃ : (∫ ω, r ω ^ 2 ∂P) ≤ ∫ ω, (F ξ ω - F (translate g' ξ) ω) ^ 2 ∂P :=
    calc
      _ ≤ ∫ ω, (D ξ - D (translate g' ξ)) ω ^ 2 ∂P := condExp_contract (hd0.sub hdg')
      _ = ∫ ω, ((F ξ - F (translate g' ξ)) -
            P[F ξ - F (translate g' ξ) | offSlabSigma ξ a b]) ω ^ 2 ∂P :=
        integral_congr_ae (hdiff.fun_comp (· ^ 2))
      _ ≤ _ := residual_contract (Foundations.Regional.noiseSigma_le hξ) (hf.sub hfg')
  change (∫ ω, (D ξ ω - D (translate g ξ) ω) ^ 2 ∂P) / 2 ≤
    2 * ((∫ ω, p ω ^ 2 ∂P) + ∫ ω, q ω ^ 2 ∂P) + ∫ ω, r ω ^ 2 ∂P at h₁
  change (∫ ω, q ω ^ 2 ∂P) = ∫ ω, p ω ^ 2 ∂P at h₂
  rw [h₂] at h₁
  change (∫ ω, (D ξ ω - D (translate g ξ) ω) ^ 2 ∂P) / 2 ≤
    4 * (∫ ω, p ω ^ 2 ∂P) + ∫ ω, (F ξ ω - F (translate g' ξ) ω) ^ 2 ∂P
  linarith only [h₁, h₃]

end KPZ.Grouping
