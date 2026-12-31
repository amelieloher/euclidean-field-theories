module

public import SigmaModel.Proofs.Bg.Laws.Variation.DensityOverlap
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Total variation and densities

`TotalVariationDensity` gives the half-L¹ formula and the normalization cost at
L7297–L7304 and L7340.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg
namespace TotalVariationDensity

private theorem half_l1 {X : Type*} [MeasurableSpace X] (base : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : base.withDensity f univ = base.withDensity g univ)
    (hfinite : base.withDensity f univ ≠ ∞) :
    tv (base.withDensity f) (base.withDensity g) = densityL1 base f g / 2 := by
  let C := base.withDensity (fun x => min (f x) (g x))
  let R := base.withDensity (fun x => f x - g x)
  let S := base.withDensity (fun x => g x - f x)
  have hR : base.withDensity f = C + R := DensityOverlap.withDensity_eq_add base hf hg
  have hS : base.withDensity g = C + S := by
    simpa only [min_comm (g _) (f _)] using DensityOverlap.withDensity_eq_add base hg hf
  have hr : R univ = S univ := DensityOverlap.residual_mass_eq base hf hg h hfinite
  have hL : densityL1 base f g = R univ + S univ := by
    simp only [R, S, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, densityL1]
    exact lintegral_add_left (hf.sub hg) _
  have hhalf : (R univ + R univ) / 2 = R univ := by
    rw [ENNReal.add_div, ENNReal.add_halves]
  rw [hL, ← hr, hhalf]
  refine le_antisymm ?_ ?_
  · refine TotalVariation.le_iff_event.mpr fun A _ => ?_
    rw [hR, hS, Measure.add_apply, Measure.add_apply, add_assoc, add_assoc]
    exact ⟨add_le_add le_rfl ((measure_mono (subset_univ A)).trans (by simp)),
      add_le_add le_rfl ((measure_mono (subset_univ A)).trans (by rw [← hr]; simp))⟩
  · let A : Set X := {x | g x ≤ f x}
    have hA : MeasurableSet A := measurableSet_le hg hf
    have hzero : S A = 0 :=
      DensityOverlap.residual_apply_eq_zero base hA fun _ hx => hx
    have hfull : R A = R univ := by
      have hz : R Aᶜ = 0 :=
        DensityOverlap.residual_apply_eq_zero base hA.compl fun _ hx => le_of_not_ge hx
      simpa [hz] using measure_add_measure_compl (μ := R) hA
    have hc : C A ≠ ∞ := ne_top_of_le_ne_top hfinite
      ((withDensity_mono (ae_of_all base fun x => min_le_left (f x) (g x)) A).trans
        (measure_mono (subset_univ A)))
    have hle := (TotalVariation.le_iff_event (μ := base.withDensity f)
      (ν := base.withDensity g)).mp le_rfl A hA
    calc
      R univ = (base.withDensity f) A - (base.withDensity g) A := by
        rw [hR, hS, Measure.add_apply, Measure.add_apply, hzero, hfull, add_zero,
          ENNReal.add_sub_cancel_left hc]
      _ ≤ _ := tsub_le_iff_left.mpr hle.1

private theorem l1_triangle {X : Type*} [MeasurableSpace X] (base : Measure X)
    {f g k : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    densityL1 base f k ≤ densityL1 base f g + densityL1 base g k := by
  unfold densityL1
  have hm : Measurable fun x => (f x - g x) + (g x - f x) := (hf.sub hg).add (hg.sub hf)
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun x => ?_
  exact (add_le_add (tsub_le_tsub_add_tsub (b := g x))
    (tsub_le_tsub_add_tsub (b := g x))).trans_eq (by ac_rfl)

private theorem l1_of_le {X : Type*} [MeasurableSpace X] {base : Measure X}
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hfin : (∫⁻ x, f x ∂base) ≠ ∞)
    (h : ∀ x, f x ≤ g x) :
    densityL1 base f g = (∫⁻ x, g x ∂base) - ∫⁻ x, f x ∂base := by
  unfold densityL1
  simp only [tsub_eq_zero_of_le (h _), zero_add]
  exact lintegral_sub hf hfin (ae_of_all base h)

private theorem l1_symm {X : Type*} [MeasurableSpace X] (base : Measure X) (f g : X → ℝ≥0∞) :
    densityL1 base f g = densityL1 base g f := by
  unfold densityL1
  simp only [add_comm]

end TotalVariationDensity

open TotalVariationDensity in
theorem TotalVariationDensity.proof : TotalVariationDensity.Stmt := by
  intro X _ base _ f g hf hg m hm hm0 hmt hg1
  have mg : base.withDensity g univ = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hg1
  have mf : base.withDensity f univ = m := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hm
  refine ⟨fun h => half_l1 base hf hg (mf.trans (h.trans mg.symm)) (mf ▸ hmt), ?_⟩
  let F : X → ℝ≥0∞ := fun x => m⁻¹ * f x
  have hF : Measurable F := hf.const_mul _
  have hF1 : ∫⁻ x, F x ∂base = 1 := by
    rw [show (∫⁻ x, F x ∂base) = m⁻¹ * ∫⁻ x, f x ∂base from lintegral_const_mul _ hf,
      hm, ENNReal.inv_mul_cancel hm0 hmt]
  have hmeasure : normalize (base.withDensity f) = base.withDensity F := by
    rw [normalize, mf, ← withDensity_smul _ hf]
    rfl
  have mF : base.withDensity F univ = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hF1
  have hbias : densityL1 base F f = (m - 1) + (1 - m) := by
    rcases le_total m 1 with h | h
    · have hfF (x : X) : f x ≤ F x := by
        calc f x = 1 * f x := (one_mul _).symm
             _ ≤ m⁻¹ * f x := by
               gcongr
               exact ENNReal.one_le_inv.mpr h
      rw [l1_symm base F f, l1_of_le hf (hm ▸ hmt) hfF, hm, hF1, tsub_eq_zero_of_le h, zero_add]
    · have hFf (x : X) : F x ≤ f x := by
        calc F x ≤ 1 * f x := by
               change m⁻¹ * f x ≤ 1 * f x
               gcongr
               exact ENNReal.inv_le_one.mpr h
             _ = f x := one_mul _
      rw [l1_of_le hF (hF1 ▸ ENNReal.one_ne_top) hFf, hm, hF1, tsub_eq_zero_of_le h, add_zero]
  have hd : (m - 1) + (1 - m) ≤ densityL1 base f g := by
    have hsub : Measurable fun x => f x - g x := hf.sub hg
    rw [← hm, ← hg1, densityL1, lintegral_add_left hsub]
    exact add_le_add (lintegral_sub_le g f hg) (lintegral_sub_le f g hf)
  rw [hmeasure, half_l1 base hF hg (mF.trans mg.symm) (mF ▸ ENNReal.one_ne_top)]
  have hbound : densityL1 base F g ≤ densityL1 base f g + ((m - 1) + (1 - m)) := by
    simpa only [hbias, add_comm] using l1_triangle base hF hf (k := g)
  refine ⟨ENNReal.div_le_div_right hbound _, ?_⟩
  calc
    densityL1 base F g / 2 ≤ (densityL1 base f g + densityL1 base f g) / 2 :=
      ENNReal.div_le_div_right (hbound.trans (add_le_add le_rfl hd)) _
    _ = _ := by rw [ENNReal.add_div, ENNReal.add_halves]

end SigmaModel.Bg
