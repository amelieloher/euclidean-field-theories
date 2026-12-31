module

public import KPZ.Statements.Foundations.TorusMeasures
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Signed images of weighted kernels, as used in Definition 6.3, the proof of Lemma 6.5 and
Step 1 of the proof of Lemma 6.6. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private theorem mul_eq_flip_lsmul :
    ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  exact mul_comm _ _

private theorem integrateSigned_density {A : Type} [MeasurableSpace A] (μ : Measure A)
    {w f : A → ℝ} (hw : Measurable w) (hi : Integrable w μ)
    (hf : Measurable f) {M : ℝ} (hM : ∀ a, |f a| ≤ M) :
    integrateSigned (μ.withDensityᵥ w) f = ∫ a, w a * f a ∂μ := by
  let P := μ.withDensity fun x => ENNReal.ofReal (w x)
  let N := μ.withDensity fun x => ENNReal.ofReal (-w x)
  let _ : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hi.2
  let _ : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hb (ρ : Measure A) [IsFiniteMeasure ρ] : ρ.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hf.aestronglyMeasurable M
      (ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (hM a))
  have hP : Integrable (fun x => (ENNReal.ofReal (w x)).toReal * f x) μ :=
    hi.pos_part.mul_bdd hf.aestronglyMeasurable (ae_of_all _ fun a => by
      simpa only [Real.norm_eq_abs] using hM a)
  have hN : Integrable (fun x => (ENNReal.ofReal (-w x)).toReal * f x) μ :=
    hi.neg.pos_part.mul_bdd hf.aestronglyMeasurable (ae_of_all _ fun a => by
      simpa only [Real.norm_eq_abs] using hM a)
  unfold integrateSigned
  have he : μ.withDensityᵥ w = P.toSignedMeasure - N.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi
  rw [he, VectorMeasure.integral_sub_vectorMeasure (hb P) (hb N), mul_eq_flip_lsmul,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  change (∫ x, f x ∂P) - (∫ x, f x ∂N) = _
  rw [show (∫ x, f x ∂P) = ∫ x, (ENNReal.ofReal (w x)).toReal * f x ∂μ from
      integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (ae_of_all _ fun _ => by simp) f,
    show (∫ x, f x ∂N) = ∫ x, (ENNReal.ofReal (-w x)).toReal * f x ∂μ from
      integral_withDensity_eq_integral_toReal_smul hw.neg.ennreal_ofReal
        (ae_of_all _ fun _ => by simp) f, ← integral_sub hP hN]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 (w x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem weightedKernel_image {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : SignedMeasure A) (κ : Kernel A B) [IsMarkovKernel κ]
    (w : A × B → ℝ) (hw : Measurable w) (hwi : Integrable w (ν.totalVariation ⊗ₘ κ)) :
    ∃ σ : SignedMeasure B,
      (∀ f : B → ℝ, Measurable f → (∃ M : ℝ, ∀ X, |f X| ≤ M) →
        Integrable (fun a => ∫ X, w (a, X) * f X ∂κ a) ν.totalVariation ∧
        integrateSigned σ f = integrateSigned ν (fun a => ∫ X, w (a, X) * f X ∂κ a)) ∧
      σ.totalVariation ≤
        ((ν.totalVariation ⊗ₘ κ).withDensity fun z => ENNReal.ofReal |w z|).map Prod.snd := by
  let P := ν.toJordanDecomposition.posPart
  let N := ν.toJordanDecomposition.negPart
  have htotal : ν.totalVariation = P + N := rfl
  have hprod : ν.totalVariation ⊗ₘ κ = P ⊗ₘ κ + N ⊗ₘ κ := by
    rw [htotal, Measure.compProd_add_left]
  have hwPN : Integrable w (P ⊗ₘ κ) ∧ Integrable w (N ⊗ₘ κ) := by
    rw [hprod, integrable_add_measure] at hwi
    exact hwi
  let ρ : SignedMeasure (A × B) := (P ⊗ₘ κ).withDensityᵥ w - (N ⊗ₘ κ).withDensityᵥ w
  have hv : ρ.variation ≤ (ν.totalVariation ⊗ₘ κ).withDensity fun z => ENNReal.ofReal |w z| :=
    calc
      _ ≤ ((P ⊗ₘ κ).withDensityᵥ w).variation + ((N ⊗ₘ κ).withDensityᵥ w).variation :=
        VectorMeasure.variation_sub_le
      _ = _ := by
        rw [Measure.variation_withDensityᵥ hwPN.1, Measure.variation_withDensityᵥ hwPN.2,
          hprod, withDensity_add_measure]
        simp only [← ofReal_norm, Real.norm_eq_abs]
  refine ⟨ρ.map Prod.snd, ?_, ?_⟩
  · rintro f hf ⟨M, hM⟩
    let g : A × B → ℝ := fun z => w z * f z.2
    have hg : Measurable g := hw.mul (hf.comp measurable_snd)
    have hgi : Integrable g (ν.totalVariation ⊗ₘ κ) :=
      hwi.mul_bdd (hf.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hM z.2))
    let F (a : A) := ∫ X, w (a, X) * f X ∂κ a
    have hF : Integrable F ν.totalVariation := hgi.integral_compProd
    have hgPN : Integrable g (P ⊗ₘ κ) ∧ Integrable g (N ⊗ₘ κ) := by
      rw [hprod, integrable_add_measure] at hgi
      exact hgi
    have hFPN : Integrable F P ∧ Integrable F N := by
      rw [htotal, integrable_add_measure] at hF
      exact hF
    have hb (τ : SignedMeasure (A × B)) : τ.Integrable (f ∘ Prod.snd) := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable M
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hM z.2))
    refine ⟨hF, ?_⟩
    have hl : integrateSigned (ρ.map Prod.snd) f =
        (∫ z, g z ∂(P ⊗ₘ κ)) - ∫ z, g z ∂(N ⊗ₘ κ) := by
      unfold integrateSigned ρ
      rw [VectorMeasure.integral_map measurable_snd hf.aestronglyMeasurable (hb _)]
      change VectorMeasure.integral ((P ⊗ₘ κ).withDensityᵥ w - (N ⊗ₘ κ).withDensityᵥ w) (f ∘ Prod.snd) (ContinuousLinearMap.mul ℝ ℝ) = _
      rw [VectorMeasure.integral_sub_vectorMeasure (hb _) (hb _)]
      change integrateSigned ((P ⊗ₘ κ).withDensityᵥ w) (f ∘ Prod.snd) -
        integrateSigned ((N ⊗ₘ κ).withDensityᵥ w) (f ∘ Prod.snd) = _
      rw [integrateSigned_density _ hw hwPN.1 (hf.comp measurable_snd) (fun z => hM z.2),
        integrateSigned_density _ hw hwPN.2 (hf.comp measurable_snd) (fun z => hM z.2)]
      rfl
    rw [hl, Measure.integral_compProd hgPN.1, Measure.integral_compProd hgPN.2]
    have hj : ν = P.toSignedMeasure - N.toSignedMeasure :=
      ν.toSignedMeasure_toJordanDecomposition.symm
    change (∫ a, F a ∂P) - (∫ a, F a ∂N) = integrateSigned ν F
    unfold integrateSigned
    rw [hj, VectorMeasure.integral_sub_vectorMeasure, mul_eq_flip_lsmul,
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
    · simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hFPN.1
    · simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hFPN.2
  · rw [SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_map_le.trans (Measure.map_mono hv measurable_snd)

public theorem weightedPositionKernelIntegral : WeightedPositionKernelIntegral.Stmt := by
  intro A _ n ν κ _ w hw hwi hrow
  have hi : Integrable w (ν.totalVariation ⊗ₘ κ) :=
    (Measure.integrable_compProd_iff hw.aestronglyMeasurable).2
      ⟨ae_of_all _ hwi, by simpa only [Real.norm_eq_abs] using hrow⟩
  obtain ⟨σ, hσ, hv⟩ := weightedKernel_image ν κ w hw hi
  refine ⟨σ, hσ, fun W hW => ?_⟩
  refine (lintegral_mono' hv le_rfl).trans ?_
  have hm : Measurable (fun z => ENNReal.ofReal |w z|) := by
    simpa only [Real.norm_eq_abs] using hw.norm.ennreal_ofReal
  rw [lintegral_map hW measurable_snd]
  change (∫⁻ z, (W ∘ Prod.snd) z ∂(ν.totalVariation ⊗ₘ κ).withDensity
    (fun z => ENNReal.ofReal |w z|)) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm
    (hW.comp measurable_snd), Measure.lintegral_compProd (hm.mul (hW.comp measurable_snd))]
  rfl

end KPZ.Foundations
