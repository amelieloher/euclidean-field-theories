module

public import KPZ.Proofs.Sec06.ShortInitial.SampleTransfer
public import KPZ.Proofs.Sec06.ShortInitial.Truncation
import KPZ.Proofs.Sec06.ShortInitial.FreeRatio
import Mathlib.MeasureTheory.Integral.Pi

/-! The two moments for Cauchy–Schwarz, from the long-initial expansion. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

@[expose] public def heights (a : ObservationShape) (r : ℕ) : ObservationShape :=
  ⟨0, 0, 0, 0, a.firstPower * r, a.secondPower * r⟩

@[expose] public def copies (k : ℕ) : ObservationShape := ⟨4*k+4, 0, 0, 0, 0, 0⟩

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T u C : ℝ} {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

public theorem height_moment (a : ObservationShape) (r : ℕ)
    (hprob : ∀ᵐ z ∂observationInputLaw μ P,
      IsPeriodic l z.1 ∧ ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i))
    {ν : PositionMeasures (heights a r).positions}
    (hν : IsObservation η d v μ P ξ T (heights a r) ν)
    (J : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hC : 0 ≤ C)
    (A : ℕ → PositionMeasures (heights a r).positions)
    (he : ExpansionError (weightedVariation 1) J C u ν A)
    (hA : ∀ j ≤ J, weightedVariation 1 (A j) ≤ ENNReal.ofReal C) :
    Integrable (fun z => heightFactor η d v ξ T a z ^ r) (observationInputLaw μ P) ∧
    (∫ z, heightFactor η d v ξ T a z ^ r ∂observationInputLaw μ P) ≤
      ((J : ℝ)+2) * C := by
  let f : (Fin (heights a r).positions → Plane) → ℝ := fun _ => 1
  have hf : Measurable f := measurable_const
  have hb (X) : |f X| ≤ 1 := by simp [f]
  obtain ⟨hi, hv⟩ := hν.2 f hf (fun _ _ _ => rfl) hb
  have heq : observationSampleIntegral η d v ξ T (heights a r) f =ᵐ[observationInputLaw μ P]
      (fun z => heightFactor η d v ξ T a z ^ r) := by
    filter_upwards [hprob] with z hz
    let _ : ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i) := hz.2
    unfold observationSampleIntegral f
    rw [integral_const, probReal_univ, one_smul, mul_one]
    simp only [heightFactor, heights, mul_pow, pow_mul]
  refine ⟨hi.congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← hv]
  have hr := scalar_remainder J hu hC zero_le_one he hf hb
  have hs := series_bound J hu hu' (M := C) (fun j => integrateSigned (A j) f)
    (fun j hj => by simpa only [one_mul] using signed_bound_one hC zero_le_one (hA j hj) hb)
  have ht := mul_le_of_le_one_right hC (show u^(J+1) ≤ 1 from pow_le_one₀ hu hu')
  linarith only [(abs_le.mp hr).2, (abs_le.mp hs).2, ht]

private theorem copies_group (k : ℕ) (i : Fin (copies k).positions) : (copies k).group i = 0 :=
  ite_eq_left (show i.val < 4*k+4 from i.isLt)

public theorem normalizer_moment (k : ℕ) (hl : 1 ≤ l) (hT : T ∈ Icc 0 1)
    (hprob : ∀ᵐ z ∂observationInputLaw μ P,
      IsPeriodic l z.1 ∧ ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i))
    {ν : PositionMeasures (copies k).positions}
    (hν : IsObservation η d v μ P ξ T (copies k) ν)
    (hu : 0 ≤ u) (hC : 0 ≤ C) (A : ℕ → PositionMeasures (copies k).positions)
    (he : ExpansionError (weightedVariation 1) (2*k+1) C u ν A)
    (hzero : ∀ j ≤ 2*k+1, ∀ f : Fin (copies k).positions → Plane → ℝ,
      (∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) →
      ∀ J : Finset (Fin (copies k).positions),
      (∀ i ∈ J, ∫ x, f i x ∂observationFreeLaw T ((copies k).group i) = 0) →
      (2*j < J.card + (copies k).firstPower + (copies k).secondPower ∨
        j < (if 0 < (copies k).firstPower then 1 else 0) +
          (if 0 < (copies k).secondPower then 1 else 0)) →
      integrateSigned (A j) (fun X => ∏ i, f i (X i)) = 0) :
    Integrable (fun z => (normalizer l T z.1 - 1)^(4*k+4)) (observationInputLaw μ P) ∧
    (∫ z, (normalizer l T z.1 - 1)^(4*k+4) ∂observationInputLaw μ P) ≤ C * u^(2*k+2) := by
  let g (x : Plane) := ratio l T x - 1
  have hm : Measurable g := (ratio_measurable l T).sub_const 1
  have hp : IsPeriodic l g := fun β hβ x => by simp only [g, ratio_periodic hl hT β hβ x]
  have hb (x) : |g x| ≤ 1 := by
    obtain ⟨hpos, hu⟩ := ratio_pos_le_two hl T x
    unfold g
    exact abs_le.mpr ⟨by linarith only [hpos], by linarith only [hu]⟩
  let F (X : Fin (copies k).positions → Plane) := ∏ i, g (X i)
  have hFm : Measurable F := Finset.measurable_prod _ fun i _ => hm.comp (measurable_pi_apply i)
  have hFp : IsPeriodicTest l F :=
    fun β hβ X => Finset.prod_congr rfl fun i _ => hp (β i) (hβ i) (X i)
  have hFb (X) : |F X| ≤ 1 := by
    unfold F
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hb _
  obtain ⟨hi, hv⟩ := hν.2 F hFm hFp hFb
  have heq : observationSampleIntegral η d v ξ T (copies k) F =ᵐ[observationInputLaw μ P]
      (fun z => (normalizer l T z.1 - 1)^(4*k+4)) := by
    filter_upwards [hprob] with z hz
    let _ : IsProbabilityMeasure (maximiser (1+T) z.1 0) := by
      simpa [observationMaximiser] using hz.2 0
    simp only [observationSampleIntegral, copies_group, observationMaximiser, ↓reduceIte,
      show (copies k).firstPower = 0 from rfl, show (copies k).secondPower = 0 from rfl,
      pow_zero, one_mul, F]
    rw [integral_fintype_prod_eq_pow g, Fintype.card_fin, centered_integral hl T z.1]
    rfl
  refine ⟨hi.congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← hv]
  have hr := scalar_remainder _ hu hC zero_le_one he hFm hFb
  have hz (j) (hj : j ≤ 2*k+1) : integrateSigned (A j) F = 0 := by
    apply hzero j hj (fun _ => g) (fun _ => ⟨hm,hp,hb⟩) Finset.univ
    · intro i _
      rw [copies_group]
      exact ratio_centered hl hT
    · left
      rw [Finset.card_univ, Fintype.card_fin]
      change 2*j < 4*k+4+0+0
      omega
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), mul_zero]), sub_zero, one_mul] at hr
  exact (le_abs_self _).trans hr

end KPZ.ShortInitial
