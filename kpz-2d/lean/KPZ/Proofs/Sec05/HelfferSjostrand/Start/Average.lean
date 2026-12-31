module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Version
public import KPZ.Proofs.Foundations.Flow.KernelBound.JetField
import KPZ.Proofs.Foundations.Flow.KernelBound.Averaging
import KPZ.Proofs.Foundations.Flow.KernelBound.WeightedMoment
import KPZ.Proofs.Foundations.Flow.SmoothVersion

/-!
# Spatial derivatives of a path average

Averaging with respect to the path law in (8.4) preserves uniform moment bounds on the spatial
derivatives of the integrand. The spatial increment identities pass through the path integral.
-/

open MeasureTheory
open scoped ENNReal Interval

namespace KPZ.Foundations.SmoothStart

open KernelProof

variable {B Ω : Type} [MeasurableSpace B] [MeasurableSpace Ω]
  {Q : Measure B} {P : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]

/-- Jensen's inequality for moments of a probability average. -/
private theorem moment_average {F : Ω × B → ℝ≥0∞} (hF : Measurable F) {p : ℕ}
    (hp : 1 ≤ p) {M : ℝ≥0∞} (hM : ∀ b, ∫⁻ ω, F (ω, b) ^ p ∂P ≤ M) :
    (∫⁻ ω, (∫⁻ b, F (ω, b) ∂Q) ^ p ∂P) ≤ M := by
  simpa only [one_mul, one_pow] using
    (lintegral_pow_weighted_average_le (μ := Q) (w := fun _ => 1) measurable_const hF hp
      (S := 1) (by rw [lintegral_one, measure_univ]) hM)

private theorem measurable_section {N : ℕ} {F : (Fin N → ℝ) × (Ω × B) → ℝ}
    (hF : Measurable F) (z : Fin N → ℝ) :
    Measurable (fun q : Ω × B => F (z, q)) :=
  hF.comp measurable_prodMk_left

/-- Smooth spatial versions of (8.4) inherit bounds from the pathwise integrand. -/
public theorem average_box_moments (N j : ℕ) {L : ℝ} (hL : 0 < L)
    (C : ℕ → ℕ → ℝ) :
    ∃ D : ℕ → ℝ, ∀ {B Ω : Type} [MeasurableSpace B] [MeasurableSpace Ω]
      (Q : Measure B) (P : Measure Ω) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
      (F : (Fin N → ℝ) × (Ω × B) → ℝ), Measurable F →
      (∀ b, ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (fun z => F (z, (ω, b)))) →
      (∀ m (α : List (Fin N)), α.length ≤ m + N → ∀ z b (p : ℕ), 1 ≤ p →
        ∫⁻ ω, ‖jetField F α (z, (ω, b))‖ₑ ^ p ∂P ≤ ENNReal.ofReal (C m p)) →
      ∃ U : Ω → (Fin N → ℝ) → ℝ,
        Measurable (Function.uncurry U) ∧
        (∀ z, ∀ᵐ ω ∂P, U ω z = ∫ b, F (z, (ω, b)) ∂Q) ∧
        (∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (U ω)) ∧
        ∀ p : ℕ, 1 ≤ p →
          ∫⁻ ω, boxDerivSup j L (U ω) ^ p ∂P ≤ ENNReal.ofReal (D p) := by
  obtain ⟨D, _, hD⟩ := exists_smoothVersion_moments smoothVersion N j hL C
  refine ⟨D, ?_⟩
  intro B Ω _ _ Q P _ _ F hF hs hmoment
  let J (α : List (Fin N)) (z : Fin N → ℝ) (ω : Ω) :=
    ∫ b, jetField F α (z, (ω, b)) ∂Q
  have hm (α : List (Fin N)) := measurable_jetField hF α
  have hj (α : List (Fin N)) : Measurable (Function.uncurry (J α)) := by
    have h := ((hm α).comp MeasurableEquiv.prodAssoc.measurable).stronglyMeasurable
    exact (h.integral_prod_right' (ν := Q)).measurable
  have hL1 (α : List (Fin N)) (z : Fin N → ℝ) :
      ∫⁻ q : Ω × B, ‖jetField F α (z, q)‖ₑ ∂P.prod Q ≤
        ENNReal.ofReal (C α.length 1) := by
    rw [lintegral_prod_symm _ (measurable_section (hm α) z).enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : B, ENNReal.ofReal (C α.length 1) ∂Q :=
        lintegral_mono fun b => by
          simpa only [pow_one] using hmoment α.length α (Nat.le_add_right _ _) z b 1 le_rfl
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hi (α : List (Fin N)) (z : Fin N → ℝ) :
      Integrable (fun q : Ω × B => jetField F α (z, q)) (P.prod Q) :=
    ⟨(measurable_section (hm α) z).aestronglyMeasurable,
      (hL1 α z).trans_lt ENNReal.ofReal_lt_top⟩
  have hJmom (m : ℕ) (α : List (Fin N)) (hα : α.length ≤ m + N)
      (z : Fin N → ℝ) (p : ℕ) (hp : 1 ≤ p) :
      ∫⁻ ω, ENNReal.ofReal |J α z ω| ^ p ∂P ≤ ENNReal.ofReal (C m p) := by
    simp_rw [← Real.norm_eq_abs, ofReal_norm]
    exact (lintegral_mono fun ω =>
      pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) p).trans
      (moment_average (Q := Q) (measurable_section (hm α) z).enorm hp
        (fun b => hmoment m α hα z b p hp))
  have hinc (α : List (Fin N)) (i : Fin N) (z : Fin N → ℝ) (r : ℝ) :
      ∀ᵐ ω ∂P, J α (z + r • Pi.single i 1) ω - J α z ω =
        ∫ θ in 0..r, J (i :: α) (z + θ • Pi.single i 1) ω := by
    let a (θ : ℝ) := z + θ • Pi.single i (1 : ℝ)
    have ha : Measurable a := measurable_const.add (measurable_id.smul_const _)
    exact ae_integral_increment
      (F₀ := fun ω b => jetField F α (z, (ω, b)))
      (F₁ := fun ω b => jetField F α (a r, (ω, b)))
      (G := fun θ b ω => jetField F (i :: α) (a θ, (ω, b)))
      (measurable_section (hm α) z) (measurable_section (hm α) (a r))
      (hi α z) (hi α (a r)) ((hm (i :: α)).comp ((ha.comp measurable_fst).prodMk measurable_snd))
      ENNReal.ofReal_ne_top (fun θ => hL1 (i :: α) (a θ))
      (fun b => (hs b).mono fun ω hω => jetField_increment F (ω, b) hω α i z r)
  obtain ⟨U, hUm, heq, hU, hD⟩ := hD Ω P J hj hJmom hinc
  exact ⟨U, hUm, heq, hU, hD⟩

end KPZ.Foundations.SmoothStart
