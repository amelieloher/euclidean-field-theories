module

public import SigmaModel.Statements.Bg.Laws.MaximalCoupling
public import SigmaModel.Proofs.Bg.Laws.Variation.DensityOverlap

/-!
# Density overlap coupling for ProbConditionalCoupling
P2:L4733–4752. The fibre calculation adapts the proof of
`Bg.MaximalCoupling` (L3836–3844) to arbitrary equal finite masses.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.ProbCoupling

private theorem inv_mass_smul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : (μ univ)⁻¹ • ((μ univ) • μ) = μ := by
  by_cases h : μ univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h]
    simp
  · rw [smul_smul, ENNReal.inv_mul_cancel h (measure_ne_top μ _), one_smul]

private theorem residual_prod_diagonal_zero {X : Type*} [MeasurableSpace X]
    {R S : Measure X} [IsFiniteMeasure S] {A : Set X} (hR : R Aᶜ = 0) (hS : S A = 0) :
    R.prod S (diagonal X) = 0 := by
  have h₁ : R.prod S (Aᶜ ×ˢ univ) = 0 := by rw [Measure.prod_prod, hR, zero_mul]
  have h₂ : R.prod S (univ ×ˢ A) = 0 := by rw [Measure.prod_prod, hS, mul_zero]
  refine measure_mono_null (fun p hp => ?_) (measure_union_null h₁ h₂)
  change p.1 = p.2 at hp
  by_cases h : p.1 ∈ A
  · exact Or.inr ⟨mem_univ _, hp ▸ h⟩
  · exact Or.inl ⟨h, mem_univ _⟩

/-- Overlap on the diagonal, with independent residuals of equal finite mass. -/
theorem density_overlap_coupling {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (base : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hm : base.withDensity f univ = base.withDensity g univ)
    (hfinite : base.withDensity f univ ≠ ∞) :
    let C := base.withDensity (fun x => min (f x) (g x))
    let R := base.withDensity (fun x => f x - g x)
    let S := base.withDensity (fun x => g x - f x)
    let π := C.map (fun x => (x, x)) + (R univ)⁻¹ • R.prod S
    Bg.IsCoupling (base.withDensity f) (base.withDensity g) π ∧
      π {p | p.1 ≠ p.2} = (∫⁻ x, (f x - g x) + (g x - f x) ∂base) / 2 := by
  intro C R S π
  have hR : base.withDensity f = C + R := Bg.DensityOverlap.withDensity_eq_add base hf hg
  have hS : base.withDensity g = C + S := by
    simpa only [min_comm (g _) (f _)] using Bg.DensityOverlap.withDensity_eq_add base hg hf
  have mR : R univ = ∫⁻ x, f x - g x ∂base := by
    simp [R, withDensity_apply _ MeasurableSet.univ]
  have mS : S univ = ∫⁻ x, g x - f x ∂base := by
    simp [S, withDensity_apply _ MeasurableSet.univ]
  have left_le : R univ ≤ base.withDensity f univ :=
    withDensity_mono (ae_of_all base fun _ => tsub_le_self) univ
  have right_le : S univ ≤ base.withDensity g univ :=
    withDensity_mono (ae_of_all base fun _ => tsub_le_self) univ
  let : IsFiniteMeasure R := ⟨lt_of_le_of_lt left_le (lt_top_iff_ne_top.mpr hfinite)⟩
  let : IsFiniteMeasure S := ⟨lt_of_le_of_lt right_le (lt_top_iff_ne_top.mpr (hm ▸ hfinite))⟩
  have heq : R univ = S univ := Bg.DensityOverlap.residual_mass_eq base hf hg hm hfinite
  have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (C.map _ + (R univ)⁻¹ • R.prod S).map Prod.fst = _
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, ← heq, inv_mass_smul,
      show Prod.fst ∘ (fun x : X => (x, x)) = id from rfl, Measure.map_id, hR]
  · change (C.map _ + (R univ)⁻¹ • R.prod S).map Prod.snd = _
    rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, heq, inv_mass_smul,
      show Prod.snd ∘ (fun x : X => (x, x)) = id from rfl, Measure.map_id, hS]
  · let A : Set X := {x | g x ≤ f x}
    have hA : MeasurableSet A := measurableSet_le hg hf
    have hzeroR : R Aᶜ = 0 :=
      Bg.DensityOverlap.residual_apply_eq_zero base hA.compl fun _ hx => le_of_not_ge hx
    have hzeroS : S A = 0 :=
      Bg.DensityOverlap.residual_apply_eq_zero base hA fun _ hx => hx
    have hzero := residual_prod_diagonal_zero hzeroR hzeroS
    have hD : MeasurableSet (diagonal X) := measurableSet_diagonal
    have hprod : R.prod S (diagonal X)ᶜ = R univ * S univ := by
      have hm : R.prod S univ = R univ * S univ := by
        rw [← univ_prod_univ, Measure.prod_prod]
      simpa only [hzero, zero_add, hm] using measure_add_measure_compl (μ := R.prod S) hD
    have hpre : (fun x : X => (x, x)) ⁻¹' (diagonal X)ᶜ = ∅ := by
      ext x
      simp
    change (C.map (fun x => (x, x)) + (R univ)⁻¹ • R.prod S : Measure (X × X))
      (diagonal X)ᶜ = _
    have hsub : Measurable fun x => f x - g x := hf.sub hg
    rw [Measure.add_apply, Measure.map_apply hdiag hD.compl, hpre, measure_empty, zero_add,
      Measure.smul_apply, smul_eq_mul, hprod, lintegral_add_left hsub, ← mR, ← mS,
      ← heq, ENNReal.add_div, ENNReal.add_halves]
    by_cases hr : R univ = 0
    · simp [hr]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel hr (measure_ne_top R _), one_mul]

end SigmaModel.ProbCoupling
