module

public import KPZ.Proofs.Sec06.Futures.Conditional
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Fubini's theorem for two independent probability kernels and signed
weights, in the conditional expectation in the proof of Lemma 6.7. -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

section Pair

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D]

private def shuffle (z : (A × C) × (B × D)) : (A × B) × (C × D) :=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

private theorem measurable_shuffle : Measurable (shuffle (A := A) (B := B) (C := C) (D := D)) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

private theorem compProd_pair_map (P : Measure A) (Q : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel A C) [IsMarkovKernel κ] (κ₂ : Kernel B D) [IsMarkovKernel κ₂] :
    ((P ⊗ₘ κ).prod (Q ⊗ₘ κ₂)).map shuffle = (P.prod Q) ⊗ₘ
      (κ.comap Prod.fst measurable_fst ×ₖ κ₂.comap Prod.snd measurable_snd) := by
  let k := κ.comap Prod.fst measurable_fst ×ₖ κ₂.comap Prod.snd measurable_snd
  let L := ((P ⊗ₘ κ).prod (Q ⊗ₘ κ₂)).map shuffle
  let R := (P.prod Q) ⊗ₘ k
  have hL : IsFiniteMeasure L := inferInstanceAs (IsFiniteMeasure
    (((P ⊗ₘ κ).prod (Q ⊗ₘ κ₂)).map shuffle))
  have hR : IsFiniteMeasure R := inferInstanceAs (IsFiniteMeasure ((P.prod Q) ⊗ₘ k))
  change L = R
  apply Measure.ext_prod
  intro s t hs ht
  let push (z : (A × B) × (C × D)) := z.1
  let proj (z : (A × B) × (C × D)) := z.2
  let Lt : Measure (A × B) := (L.restrict (proj ⁻¹' t)).map push
  let Rt : Measure (A × B) := (R.restrict (proj ⁻¹' t)).map push
  have hLt : IsFiniteMeasure Lt := inferInstanceAs (IsFiniteMeasure
    ((L.restrict (proj ⁻¹' t)).map push))
  have hRt : IsFiniteMeasure Rt := inferInstanceAs (IsFiniteMeasure
    ((R.restrict (proj ⁻¹' t)).map push))
  have happly (N : Measure ((A × B) × (C × D))) {u : Set (A × B)} (hu : MeasurableSet u) :
      ((N.restrict (proj ⁻¹' t)).map push) u = N (u ×ˢ t) := by
    rw [Measure.map_apply measurable_fst hu, Measure.restrict_apply (measurable_fst hu)]
    rfl
  suffices hh : Lt = Rt by
    exact (happly L hs).symm.trans ((congrArg (fun μ : Measure (A × B) => μ s) hh).trans (happly R hs))
  apply Measure.ext_prod
  intro s₁ s₂ hs₁ hs₂
  rw [happly L (hs₁.prod hs₂), happly R (hs₁.prod hs₂)]
  let fst' (z : (A × B) × (C × D)) := z.1
  let Ls := (L.restrict (fst' ⁻¹' (s₁ ×ˢ s₂))).map proj
  let Rs := (R.restrict (fst' ⁻¹' (s₁ ×ˢ s₂))).map proj
  have hLs : IsFiniteMeasure Ls := inferInstanceAs (IsFiniteMeasure
    ((L.restrict (fst' ⁻¹' (s₁ ×ˢ s₂))).map proj))
  have hRs : IsFiniteMeasure Rs := inferInstanceAs (IsFiniteMeasure
    ((R.restrict (fst' ⁻¹' (s₁ ×ˢ s₂))).map proj))
  have happly' (N : Measure ((A × B) × (C × D))) {u : Set (C × D)} (hu : MeasurableSet u) :
      ((N.restrict (fst' ⁻¹' (s₁ ×ˢ s₂))).map proj) u = N ((s₁ ×ˢ s₂) ×ˢ u) := by
    rw [Measure.map_apply measurable_snd hu, Measure.restrict_apply (measurable_snd hu), inter_comm]
    rfl
  suffices hh : Ls = Rs by
    exact (happly' L ht).symm.trans ((congrArg (fun μ : Measure (C × D) => μ t) hh).trans (happly' R ht))
  apply Measure.ext_prod
  intro t₁ t₂ ht₁ ht₂
  rw [happly' L (ht₁.prod ht₂), happly' R (ht₁.prod ht₂)]
  change (((P ⊗ₘ κ).prod (Q ⊗ₘ κ₂)).map shuffle) ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) =
    ((P.prod Q) ⊗ₘ k) ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂))
  rw [Measure.map_apply measurable_shuffle ((hs₁.prod hs₂).prod (ht₁.prod ht₂)),
    show shuffle ⁻¹' ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) = (s₁ ×ˢ t₁) ×ˢ (s₂ ×ˢ t₂) by
      ext z
      simp only [shuffle, mem_preimage, mem_prod]
      tauto,
    Measure.prod_prod, Measure.compProd_apply_prod hs₁ ht₁, Measure.compProd_apply_prod hs₂ ht₂,
    Measure.compProd_apply_prod (hs₁.prod hs₂) (ht₁.prod ht₂)]
  have he (z : A × B) : k z (t₁ ×ˢ t₂) = κ z.1 t₁ * κ₂ z.2 t₂ := by
    simp only [k, Kernel.prod_apply, Kernel.comap_apply, Measure.prod_prod]
  simp only [he]
  rw [← Measure.prod_restrict]
  exact (lintegral_prod_mul (κ.measurable_coe ht₁).aemeasurable
    (κ₂.measurable_coe ht₂).aemeasurable).symm

/-- Bounded measurable joint tests may be read out by successively averaging
the two weighted endpoint laws. -/
public theorem pair_readout_integral (P : Measure A) (Q : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel A C) [IsMarkovKernel κ] (κ₂ : Kernel B D) [IsMarkovKernel κ₂]
    {w₁ : A → ℝ} (hm₁ : Measurable w₁) (hi₁ : Integrable w₁ P)
    {w₂ : B → ℝ} (hm₂ : Measurable w₂) (hi₂ : Integrable w₂ Q)
    {f : C × D → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    (∫ ω, w₁ ω.1 * w₂ ω.2 * (∫ X, f X ∂(κ ω.1).prod (κ₂ ω.2)) ∂P.prod Q) =
      ∫ a, w₁ a * ∫ X, (∫ b, w₂ b * ∫ Y, f (X,Y) ∂κ₂ b ∂Q) ∂κ a ∂P := by
  let F (z : (A × C) × (B × D)) := w₁ z.1.1 * w₂ z.2.1 * f (z.1.2,z.2.2)
  let G (z : (A × B) × (C × D)) := w₁ z.1.1 * w₂ z.1.2 * f z.2
  let k := κ.comap Prod.fst measurable_fst ×ₖ κ₂.comap Prod.snd measurable_snd
  let L := (P ⊗ₘ κ).prod (Q ⊗ₘ κ₂)
  let R := (P.prod Q) ⊗ₘ k
  have hL : IsFiniteMeasure L := inferInstanceAs (IsFiniteMeasure ((P ⊗ₘ κ).prod (Q ⊗ₘ κ₂)))
  have hR : IsFiniteMeasure R := inferInstanceAs (IsFiniteMeasure ((P.prod Q) ⊗ₘ k))
  have hmap : L.map shuffle = R := compProd_pair_map P Q κ κ₂
  have hFm : Measurable F := ((hm₁.comp measurable_fst.fst).mul (hm₂.comp measurable_snd.fst)).mul
    (hf.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have hGm : Measurable G :=
    ((hm₁.comp measurable_fst.fst).mul (hm₂.comp measurable_fst.snd)).mul (hf.comp measurable_snd)
  have hp (p : A × C) : Integrable (fun z : B × D => F (p,z)) (Q ⊗ₘ κ₂) := by
    have hi : Integrable (fun z : B × D => w₂ z.1) (Q ⊗ₘ κ₂) :=
      (integrable_map_measure hm₂.aestronglyMeasurable measurable_fst.aemeasurable).mp (by
        change Integrable w₂ (Q ⊗ₘ κ₂).fst
        simpa only [Measure.fst_compProd] using hi₂)
    refine ((hi.abs.const_mul (|w₁ p.1| * |M|))).mono'
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    change ‖w₁ p.1 * w₂ z.1 * f (p.2,z.2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_right_comm (|w₁ p.1|)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hM (p.2,z.2)).trans (le_abs_self _)) (abs_nonneg _))
      (abs_nonneg _)
  have hFi : Integrable F L := by
    have hi : Integrable (fun z : A × C => w₁ z.1) (P ⊗ₘ κ) :=
      (integrable_map_measure hm₁.aestronglyMeasurable measurable_fst.aemeasurable).mp (by
        change Integrable w₁ (P ⊗ₘ κ).fst
        simpa only [Measure.fst_compProd] using hi₁)
    refine (integrable_prod_iff hFm.aestronglyMeasurable).mpr ⟨ae_of_all _ hp, ?_⟩
    let N := ∫ z : B × D, |w₂ z.1| ∂Q ⊗ₘ κ₂
    refine (hi.abs.const_mul (|M| * N)).mono' (hFm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    change |∫ y : B × D, ‖F (z,y)‖ ∂Q ⊗ₘ κ₂| ≤ (|M| * N) * |w₁ z.1|
    rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    rw [mul_right_comm |M|, mul_comm |M| |w₁ z.1|]
    dsimp only [N]
    rw [← integral_const_mul]
    apply integral_mono_ae (hp z).norm
    · have hJ : Integrable (fun z : B × D => w₂ z.1) (Q ⊗ₘ κ₂) :=
        (integrable_map_measure hm₂.aestronglyMeasurable measurable_fst.aemeasurable).mp (by
          change Integrable w₂ (Q ⊗ₘ κ₂).fst
          simpa only [Measure.fst_compProd] using hi₂)
      exact hJ.abs.const_mul _
    · filter_upwards with y
      change ‖w₁ z.1 * w₂ y.1 * f (z.2,y.2)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_right_comm (|w₁ z.1|)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hM (z.2,y.2)).trans (le_abs_self _)) (abs_nonneg _))
        (abs_nonneg _)
  have hGi : Integrable G R := by
    rw [← hmap]
    exact (integrable_map_measure hGm.aestronglyMeasurable measurable_shuffle.aemeasurable).mpr hFi
  have hh : (∫ z, G z ∂R) = ∫ z, F z ∂L := by
    rw [← hmap, integral_map measurable_shuffle.aemeasurable hGm.aestronglyMeasurable]
    rfl
  rw [Measure.integral_compProd hGi, integral_prod F hFi] at hh
  have hh₁ (ω : A × B) : (∫ z, G (ω,z) ∂k ω) =
      w₁ ω.1 * w₂ ω.2 * (∫ X, f X ∂(κ ω.1).prod (κ₂ ω.2)) := by
    simp only [G, integral_const_mul, k, Kernel.prod_apply, Kernel.comap_apply]
  have hh₂ (p : A × C) : (∫ y, F (p,y) ∂Q ⊗ₘ κ₂) =
      w₁ p.1 * ∫ b, w₂ b * ∫ Y, f (p.2,Y) ∂κ₂ b ∂Q := by
    rw [Measure.integral_compProd (hp p)]
    simp only [F, mul_assoc, integral_const_mul]
  simp_rw [hh₁,hh₂] at hh
  rw [hh]
  rw [Measure.integral_compProd]
  · simp only [integral_const_mul]
  · simpa only [hh₂] using hFi.integral_prod_left

end Pair
end KPZ.Futures
