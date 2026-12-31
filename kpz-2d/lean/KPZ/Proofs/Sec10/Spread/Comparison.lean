module

public import KPZ.Proofs.Sec10.Spread.Clipping
import Mathlib.MeasureTheory.Measure.Prod

/-! Comparing the two independent futures with two disjoint local masses. -/

open MeasureTheory ProbabilityTheory

namespace KPZ.Spread

private theorem integral_preserving {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} {f : U → V} (hf : MeasurePreserving f P Q)
    {g : V → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂P) = ∫ y, g y ∂Q := by
  have he := integral_map (μ := P) (f := g) hf.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hf.map_eq] at he
  exact he.symm

public theorem averaged_comparison {H Ω : Type*} [MeasurableSpace H] [MeasurableSpace Ω]
    {μ : Measure H} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {X Y B C : H × Ω → ℝ} {a : H → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hB : Measurable B) (hC : Measurable C)
    (ha : Measurable a)
    (hind : ∀ h : H, IndepFun (fun ω => B (h, ω)) (fun ω => C (h, ω) + a h) P)
    {e : ℝ} (hBerr : ∫ q, cappedDist (X q) (B q) ∂μ.prod P ≤ e)
    (hCerr : ∫ q, cappedDist (Y q) (C q) ∂μ.prod P ≤ e) :
    (∫ q : H × (Ω × Ω), cappedDist (X (q.1, q.2.1)) (X (q.1, q.2.2)) ∂μ.prod (P.prod P)) ≤
      2 * (∫ q, cappedDist (X q) (Y q + a q.1) ∂μ.prod P) + 6 * e := by
  let Q := μ.prod (P.prod P)
  let π₁ (q : H × (Ω × Ω)) := (q.1, q.2.1)
  let π₂ (q : H × (Ω × Ω)) := (q.1, q.2.2)
  have hπ₁ : MeasurePreserving π₁ Q (μ.prod P) :=
    (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := P) (ν := P))
  have hπ₂ : MeasurePreserving π₂ Q (μ.prod P) :=
    (MeasurePreserving.id μ).prod (measurePreserving_snd (μ := P) (ν := P))
  let C' (q : H × Ω) := C q + a q.1
  let Y' (q : H × Ω) := Y q + a q.1
  have hC' : Measurable C' := hC.add (ha.comp measurable_fst)
  have hY' : Measurable Y' := hY.add (ha.comp measurable_fst)
  have htip : (∫ q, cappedDist (B (π₁ q)) (B (π₂ q)) ∂Q) ≤
      2 * ∫ q, cappedDist (B q) (C' q) ∂μ.prod P := by
    have hi₀ := integrable_cappedDist (P := Q) (hB.comp hπ₁.measurable) (hB.comp hπ₂.measurable)
    have hi₁ := integrable_cappedDist (P := μ.prod P) hB hC'
    have he := integral_prod _ hi₀
    simp only [Function.comp_apply] at he
    rw [he, integral_prod _ hi₁, ← integral_const_mul]
    apply integral_mono hi₀.integral_prod_left (hi₁.integral_prod_left.const_mul _)
    intro h
    exact independent_comparison (hB.comp measurable_prodMk_left) (hC'.comp measurable_prodMk_left)
      (hind h)
  have h₀ : (∫ q, cappedDist (X (π₁ q)) (X (π₂ q)) ∂Q) ≤
      (∫ q, cappedDist (B (π₁ q)) (B (π₂ q)) ∂Q) + 2 * e := by
    have hi₁ := integrable_cappedDist (P := Q) (hX.comp hπ₁.measurable) (hB.comp hπ₁.measurable)
    have hi₂ := integrable_cappedDist (P := Q) (hX.comp hπ₂.measurable) (hB.comp hπ₂.measurable)
    have hiB := integrable_cappedDist (P := Q) (hB.comp hπ₁.measurable) (hB.comp hπ₂.measurable)
    calc
      _ ≤ ∫ q, (cappedDist (X (π₁ q)) (B (π₁ q)) + cappedDist (B (π₁ q)) (B (π₂ q))) +
        cappedDist (X (π₂ q)) (B (π₂ q)) ∂Q := by
        apply integral_mono (integrable_cappedDist (hX.comp hπ₁.measurable) (hX.comp hπ₂.measurable))
          ((hi₁.add hiB).add hi₂)
        intro q
        have h₁ := cappedDist_triangle (X (π₁ q)) (B (π₁ q)) (X (π₂ q))
        have h₂ := cappedDist_triangle (B (π₁ q)) (B (π₂ q)) (X (π₂ q))
        rw [cappedDist_comm (B (π₂ q)) (X (π₂ q))] at h₂
        simpa only [Pi.add_apply, Function.comp_apply] using (show _ ≤ _ by linarith [h₁, h₂] :
          cappedDist (X (π₁ q)) (X (π₂ q)) ≤
            cappedDist (X (π₁ q)) (B (π₁ q)) + cappedDist (B (π₁ q)) (B (π₂ q)) +
              cappedDist (X (π₂ q)) (B (π₂ q)))
      _ ≤ _ := by
        have hs := integral_add (hi₁.add hiB) hi₂
        have hs' := integral_add hi₁ hiB
        simp only [Pi.add_apply, Function.comp_apply] at hs hs'
        rw [hs, hs', integral_preserving hπ₁ (measurable_cappedDist hX hB),
          integral_preserving hπ₂ (measurable_cappedDist hX hB)]
        linarith
  have h₁ : (∫ q, cappedDist (B q) (C' q) ∂μ.prod P) ≤
      (∫ q, cappedDist (X q) (Y' q) ∂μ.prod P) + 2 * e := by
    have hi₀ := integrable_cappedDist (P := μ.prod P) hX hB
    have hi₁ := integrable_cappedDist (P := μ.prod P) hY hC
    have hiXY := integrable_cappedDist (P := μ.prod P) hX hY'
    calc
      _ ≤ ∫ q, (cappedDist (X q) (B q) + cappedDist (X q) (Y' q)) +
        cappedDist (Y q) (C q) ∂μ.prod P := by
        apply integral_mono (integrable_cappedDist hB hC') ((hi₀.add hiXY).add hi₁)
        intro q
        have he : cappedDist (Y' q) (C' q) = cappedDist (Y q) (C q) := by
          simp only [C', Y', cappedDist, add_sub_add_right_eq_sub]
        have h₁ := cappedDist_triangle (B q) (X q) (C' q)
        have h₂ := cappedDist_triangle (X q) (Y' q) (C' q)
        rw [cappedDist_comm (B q) (X q)] at h₁
        rw [he] at h₂
        simp only [Pi.add_apply]
        linarith
      _ ≤ _ := by
        have hs := integral_add (hi₀.add hiXY) hi₁
        simp only [Pi.add_apply] at hs
        rw [hs, integral_add hi₀ hiXY]
        linarith
  change _ ≤ 2 * (∫ q, cappedDist (X q) (Y' q) ∂μ.prod P) + 6 * e
  linarith

end KPZ.Spread
