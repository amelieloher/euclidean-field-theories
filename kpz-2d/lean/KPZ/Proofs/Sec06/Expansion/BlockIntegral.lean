module

public import Mathlib.MeasureTheory.Integral.Prod

/-! Two successive blockwise integral estimates commute with averaging
the independent input and output blocks of Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory

namespace KPZ.Expansion

private theorem absBound_integrable {E : Type*} [MeasurableSpace E]
    {f : E → ℝ} (hf : Measurable f) {μ : Measure E} [IsFiniteMeasure μ]
    (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M) : Integrable f μ :=
  let ⟨_,hM⟩ := hb
  Integrable.of_bound hf.aestronglyMeasurable _
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hM x))

/-- Successive slice estimates on independent blocks give an estimate on
the joint test, even when it does not factor across the blocks. -/
public theorem blockIntegral_bound {X A B C D : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure X) (ν₁ : Measure A) (ν₂ : Measure B) (ρ₁ : Measure C) (ρ₂ : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {F : X × (A × B) → ℝ} {G : X × (C × B) → ℝ} {H : X × (C × D) → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (hFb : ∃ M, ∀ x, |F x| ≤ M) (hGb : ∃ M, ∀ x, |G x| ≤ M)
    (hHb : ∃ M, ∀ x, |H x| ≤ M) {C₁ C₂ e₁ e₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (h₁ : ∀ x z₂, (∫ z₁, F (x,z₁,z₂) ∂ν₁) ≤ C₁ * ((∫ y₁, G (x,y₁,z₂) ∂ρ₁)+e₁))
    (h₂ : ∀ x y₁, (∫ z₂, G (x,y₁,z₂) ∂ν₂) ≤ C₂ * ((∫ y₂, H (x,y₁,y₂) ∂ρ₂)+e₂)) :
    (∫ z, F z ∂μ.prod (ν₁.prod ν₂)) ≤
      C₁ * (C₂ * ((∫ y, H y ∂μ.prod (ρ₁.prod ρ₂)) + e₂) + e₁) := by
  let F' (x : X) (z : A × B) := F (x,z)
  let G' (x : X) (z : C × B) := G (x,z)
  let H' (x : X) (z : C × D) := H (x,z)
  have hFI : Integrable F (μ.prod (ν₁.prod ν₂)) := absBound_integrable hF hFb
  have hHI : Integrable H (μ.prod (ρ₁.prod ρ₂)) := absBound_integrable hH hHb
  have hF' (x : X) : Integrable (F' x) (ν₁.prod ν₂) :=
    absBound_integrable (hF.comp (measurable_const.prodMk measurable_id))
      (hFb.imp fun _ h => fun z => h (x,z))
  have hG' (x : X) : Integrable (G' x) (ρ₁.prod ν₂) :=
    absBound_integrable (hG.comp (measurable_const.prodMk measurable_id))
      (hGb.imp fun _ h => fun z => h (x,z))
  have hH' (x : X) : Integrable (H' x) (ρ₁.prod ρ₂) :=
    absBound_integrable (hH.comp (measurable_const.prodMk measurable_id))
      (hHb.imp fun _ h => fun z => h (x,z))
  have hcomp₁ (x : X) :
      (∫ z, F' x z ∂ν₁.prod ν₂) ≤ C₁ * ((∫ z, G' x z ∂ρ₁.prod ν₂)+e₁) := by
    rw [integral_prod_symm _ (hF' x),integral_prod_symm _ (hG' x),
      ← (show (∫ _ : B, e₁ ∂ν₂) = e₁ by simp), ← integral_add' (hG' x).integral_prod_right (integrable_const _),
      ← integral_const_mul]
    exact integral_mono (hF' x).integral_prod_right
      (((hG' x).integral_prod_right.add (integrable_const _)).const_mul _) (h₁ x)
  have hcomp₂ (x : X) :
      (∫ z, G' x z ∂ρ₁.prod ν₂) ≤ C₂ * ((∫ z, H' x z ∂ρ₁.prod ρ₂)+e₂) := by
    rw [integral_prod _ (hG' x),integral_prod _ (hH' x),
      ← (show (∫ _ : C, e₂ ∂ρ₁) = e₂ by simp), ← integral_add' (hH' x).integral_prod_left (integrable_const _),
      ← integral_const_mul]
    exact integral_mono (hG' x).integral_prod_left
      (((hH' x).integral_prod_left.add (integrable_const _)).const_mul _) (h₂ x)
  rw [integral_prod _ hFI,integral_prod _ hHI]
  have hR : Integrable (fun x => C₁ * (C₂ * ((∫ z, H' x z ∂ρ₁.prod ρ₂)+e₂)+e₁)) μ :=
    ((((hHI.integral_prod_left.add (integrable_const e₂)).const_mul C₂).add
      (integrable_const e₁)).const_mul C₁)
  refine (integral_mono hFI.integral_prod_left hR (fun x =>
    (hcomp₁ x).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hcomp₂ x) _) hC₁))).trans_eq ?_
  have hHsum : Integrable (fun x => (∫ y, H' x y ∂ρ₁.prod ρ₂) + e₂) μ :=
    hHI.integral_prod_left.add (integrable_const e₂)
  rw [integral_const_mul,integral_add (hHsum.const_mul C₂) (integrable_const e₁),
    integral_const_mul,integral_add hHI.integral_prod_left (integrable_const e₂)]
  simp only [integral_const,probReal_univ,one_smul]

end KPZ.Expansion
