module

public import SigmaModel.Statements.Bg.Laws.MaximalCoupling
public import SigmaModel.Proofs.Bg.Laws.Variation.DensityOverlap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity

/-!
# A measurable maximal coupling of densities

The jointly measurable observation densities at L764–L772 admit the maximal
coupling used at L3826 and L3836–L3844.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel.Bg
namespace MaximalCoupling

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

private theorem fiber_coupling {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (base : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : (∫⁻ x, f x ∂base) = 1) (hg1 : (∫⁻ x, g x ∂base) = 1) :
    let C := base.withDensity (fun x => min (f x) (g x))
    let R := base.withDensity (fun x => f x - g x)
    let S := base.withDensity (fun x => g x - f x)
    let π := C.map (fun x => (x, x)) + (R univ)⁻¹ • R.prod S
    IsCoupling (base.withDensity f) (base.withDensity g) π ∧
      π {p | p.1 ≠ p.2} = (∫⁻ x, (f x - g x) + (g x - f x) ∂base) / 2 := by
  intro C R S π
  have hR : base.withDensity f = C + R := DensityOverlap.withDensity_eq_add base hf hg
  have hS : base.withDensity g = C + S := by
    simpa only [min_comm (g _) (f _)] using DensityOverlap.withDensity_eq_add base hg hf
  have mR : R univ = ∫⁻ x, f x - g x ∂base := by
    simp [R, withDensity_apply _ MeasurableSet.univ]
  have mS : S univ = ∫⁻ x, g x - f x ∂base := by
    simp [S, withDensity_apply _ MeasurableSet.univ]
  have left_le : R univ ≤ 1 := by
    rw [mR, ← hf1]
    exact lintegral_mono fun _ => tsub_le_self
  have right_le : S univ ≤ 1 := by
    rw [mS, ← hg1]
    exact lintegral_mono fun _ => tsub_le_self
  let : IsFiniteMeasure R := ⟨left_le.trans_lt ENNReal.one_lt_top⟩
  let : IsFiniteMeasure S := ⟨right_le.trans_lt ENNReal.one_lt_top⟩
  have heq : R univ = S univ := by
    apply DensityOverlap.residual_mass_eq base hf hg
    · simp [withDensity_apply _ MeasurableSet.univ, hf1, hg1]
    · simp [withDensity_apply _ MeasurableSet.univ, hf1]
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
      DensityOverlap.residual_apply_eq_zero base hA.compl fun _ hx => le_of_not_ge hx
    have hzeroS : S A = 0 :=
      DensityOverlap.residual_apply_eq_zero base hA fun _ hx => hx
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

end MaximalCoupling

open MaximalCoupling in
theorem MaximalCoupling.proof : MaximalCoupling.Stmt := by
  intro Ω X _ _ _ base _ f g hf hg hf1 hg1
  let B := Kernel.const Ω base
  let C := B.withDensity fun η x => min (f (η, x)) (g (η, x))
  let R := B.withDensity fun η x => f (η, x) - g (η, x)
  let S := B.withDensity fun η x => g (η, x) - f (η, x)
  have hC η : C η = base.withDensity (fun x => min (f (η, x)) (g (η, x))) := by
    simp only [C, Kernel.withDensity_apply B (f := fun ω x => min (f (ω, x)) (g (ω, x)))
      (hf.min hg), show B η = base from Kernel.const_apply base η]
  have hR η : R η = base.withDensity (fun x => f (η, x) - g (η, x)) := by
    simp only [R, Kernel.withDensity_apply B (f := fun ω x => f (ω, x) - g (ω, x))
      (hf.sub hg), show B η = base from Kernel.const_apply base η]
  have hS η : S η = base.withDensity (fun x => g (η, x) - f (η, x)) := by
    simp only [S, Kernel.withDensity_apply B (f := fun ω x => g (ω, x) - f (ω, x))
      (hg.sub hf), show B η = base from Kernel.const_apply base η]
  let : IsFiniteKernel R := ⟨1, ENNReal.one_lt_top, fun η => by
    rw [hR, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hf1 η]
    exact lintegral_mono fun _ => tsub_le_self⟩
  let : IsFiniteKernel S := ⟨1, ENNReal.one_lt_top, fun η => by
    rw [hS, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hg1 η]
    exact lintegral_mono fun _ => tsub_le_self⟩
  have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  let D := C.map (fun x => (x, x))
  let κ : Kernel Ω (X × X) :=
    ⟨fun η => D η + (R η univ)⁻¹ • (R.prod S) η,
      Measure.measurable_of_measurable_coe _ fun A hA => by
        simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        exact (D.measurable_coe hA).add
          ((R.measurable_coe MeasurableSet.univ).inv.mul ((R.prod S).measurable_coe hA))⟩
  have fiber (η : Ω) :
      IsCoupling (base.withDensity fun x => f (η, x)) (base.withDensity fun x => g (η, x))
        (κ η) ∧ κ η {p | p.1 ≠ p.2} =
          (∫⁻ x, (f (η, x) - g (η, x)) + (g (η, x) - f (η, x)) ∂base) / 2 := by
    simpa only [κ, Kernel.coe_mk, D, Kernel.map_apply _ hdiag, Kernel.prod_apply, hC, hR, hS,
      Function.comp_def]
      using fiber_coupling base (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
        (hf1 η) (hg1 η)
  refine ⟨κ, ⟨fun η => ⟨?_⟩⟩, fiber⟩
  have h := congrArg (fun μ : Measure X => μ univ) (fiber η).1.1
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, hf1 η] using h

end SigmaModel.Bg
