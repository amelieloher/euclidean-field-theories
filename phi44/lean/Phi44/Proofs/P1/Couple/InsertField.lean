module

public import Phi44.Proofs.P1.Couple.GaussianSpan
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Inserting the Fourier-multiplied field into the coupling and adding
the two pairing costs, as used at paper line 3360. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

private theorem pairing_sub (v : Site →₀ ℝ) (f g : Field) :
    finsuppPairing v (f - g) = finsuppPairing v f - finsuppPairing v g := by
  simp only [finsuppPairing, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_measurable (v : Site →₀ ℝ) : Measurable (finsuppPairing v) := by
  unfold finsuppPairing Finsupp.sum
  exact Finset.measurable_sum _ fun x _ => measurable_const.mul (measurable_pi_apply x)

/-- A shift-equivariant replacement for the third coordinate can be inserted
as the second coordinate. The squared pairing cost against the first
coordinate is bounded by twice the sum of the two squared costs. -/
public theorem coupling_insert_field
    (P : Measure (Field × Field × Field)) [IsProbabilityMeasure P] (hP : IsShiftInvariant P)
    (Y : Field × Field × Field → Field) (hY : Measurable Y)
    (hshift : ∀ y : Site, (Y ∘ shiftTriple y) =ᵐ[P] shiftField y ∘ Y)
    (r₁ r₂ : (Site →₀ ℝ) → ℝ≥0∞)
    (h₁ : ∀ v, (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂P) ≤ r₁ v)
    (h₂ : ∀ v, (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.2.2 - Y t) ^ 2) ∂P) ≤ r₂ v) :
    ∃ Q : Measure (Field × Field × Field), IsProbabilityMeasure Q ∧ IsShiftInvariant Q ∧
      Q.map Prod.fst = P.map Prod.fst ∧
      Q.map (fun t => t.2.1) = P.map Y ∧
      Q.map (fun t => t.2.2) = P.map (fun t => t.2.2) ∧
      ∀ v : Site →₀ ℝ,
        (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.1) ^ 2) ∂Q) ≤ 2 * (r₁ v + r₂ v) ∧
        (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂Q) ≤ r₁ v := by
  let Ω := Field × Field × Field
  let F : Ω → Ω := fun t => (t.1, Y t, t.2.2)
  have hF : Measurable F := measurable_fst.prodMk
    (hY.prodMk (measurable_snd.comp measurable_snd))
  have hm₁ : Measurable (fun t : Ω => t.2.1) := measurable_fst.comp measurable_snd
  have hm₂ : Measurable (fun t : Ω => t.2.2) := measurable_snd.comp measurable_snd
  refine ⟨P.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance,
    coupling_insert_shiftInvariant P hP Y hY hshift, ?_, ?_, ?_, fun v => ?_⟩
  · rw [Measure.map_map measurable_fst hF]
    rfl
  · rw [Measure.map_map hm₁ hF]
    rfl
  · rw [Measure.map_map hm₂ hF]
    rfl
  · have hm (X Z : Ω → Field) (hX : Measurable X) (hZ : Measurable Z) :
        Measurable (fun t => ENNReal.ofReal (finsuppPairing v (X t - Z t) ^ 2)) :=
      (((pairing_measurable v).comp (hX.sub hZ)).pow_const 2).ennreal_ofReal
    rw [lintegral_map (hm _ _ measurable_fst hm₁) hF, lintegral_map (hm _ _ measurable_fst hm₂) hF]
    refine ⟨?_, h₁ v⟩
    let a (t : Ω) := finsuppPairing v (t.1 - t.2.2) ^ 2
    let b (t : Ω) := finsuppPairing v (t.2.2 - Y t) ^ 2
    have hab (t : Ω) : finsuppPairing v (t.1 - Y t) ^ 2 ≤ 2 * a t + 2 * b t := by
      simp only [a, b, pairing_sub]
      nlinarith only [sq_nonneg ((finsuppPairing v t.1 - finsuppPairing v t.2.2) -
        (finsuppPairing v t.2.2 - finsuppPairing v (Y t)))]
    calc
      _ ≤ ∫⁻ t, 2 * ENNReal.ofReal (a t) + 2 * ENNReal.ofReal (b t) ∂P := by
        apply lintegral_mono
        intro t
        change ENNReal.ofReal (finsuppPairing v (t.1 - Y t) ^ 2) ≤ _
        have hh := ENNReal.ofReal_le_ofReal (hab t)
        rw [ENNReal.ofReal_add (by dsimp only [a]; positivity) (by dsimp only [b]; positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hh
        exact hh
      _ = 2 * ((∫⁻ t, ENNReal.ofReal (a t) ∂P) + (∫⁻ t, ENNReal.ofReal (b t) ∂P)) := by
        have ha : Measurable (fun t => (2 : ℝ≥0∞) * ENNReal.ofReal (a t)) :=
          measurable_const.mul (hm _ _ measurable_fst hm₂)
        rw [lintegral_add_left ha,
          lintegral_const_mul _ (hm _ _ measurable_fst hm₂), lintegral_const_mul _ (hm _ _ hm₂ hY), mul_add]
      _ ≤ _ := mul_le_mul' le_rfl (add_le_add (h₁ v) (h₂ v))

end Phi44.Proofs
