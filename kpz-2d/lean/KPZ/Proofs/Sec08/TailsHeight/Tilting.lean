module

public import KPZ.Proofs.Sec08.TailsHeight.Frozen
import KPZ.Proofs.Sec08.TailsHeight.NoiseObservable
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Law.Approx
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Translating the noise after expanding the numerator

This proves the integral identity in Step 3 of the proof of Lemma 8.2, before
dividing the denominator by the bridge density.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

private theorem min_one_div {M R : ℝ≥0∞} (hM : M ≠ ⊤) (hR : R ≠ 0) (hRt : R ≠ ⊤) :
    min 1 (M / R) = M / max R M := by
  rcases le_total M R with h | h
  · rw [max_eq_left h, min_eq_right]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hR) (Or.inl hRt)).mpr (by simpa using h)
  · have hm : M ≠ 0 := (pos_iff_ne_zero.mp ((pos_iff_ne_zero.mpr hR).trans_le h))
    rw [max_eq_right h, ENNReal.div_self hm hM, min_eq_left]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hR) (Or.inl hRt)).mpr (by simpa using h)

noncomputable section

/-- The expected capped mass can be computed with the same numerator profile at every position. -/
public theorem frozen_survival_translation {n : ℕ} (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (J : Fin n → Set ℝ) (hJ : ∀ i, MeasurableSet (J i)) (hfin : ∀ i, volume (J i) < ⊤)
    (hshift : ∀ a : Fin n → Plane, ∃ g : ℝ → Plane, Measurable g ∧
      ∀ i r, r ∈ J i → g r = a i)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ) (hξ : IsWhiteNoise l ξ P)
    (q : (Fin n → Plane) → ℝ≥0∞) (hq : Measurable q)
    (hq1 : ∫⁻ a, q a = 1)
    (c z : ℝ)
    (hmass : ∀ᵐ ω ∂P, (∫⁻ a, q a *
      ENNReal.ofReal (Real.exp (ξ (frozenProfile η d v l J a) ω - c))) ≠ ⊤) :
    (∫⁻ ω, min 1 ((∫⁻ a, q a *
      ENNReal.ofReal (Real.exp (ξ (frozenProfile η d v l J a) ω - c))) /
        ENNReal.ofReal (Real.exp z)) ∂P) =
    ∫⁻ a, q a * ∫⁻ ω,
      ENNReal.ofReal (Real.exp (ξ (frozenProfile η d v l J 0) ω - c)) /
        max (ENNReal.ofReal (Real.exp z)) (∫⁻ u, q (a + u) *
          ENNReal.ofReal (Real.exp (ξ (frozenProfile η d v l J u) ω - c))) ∂P := by
  let f := frozenProfile η d v l J
  let W := fun (a : Fin n → Plane) (ω : Ω) => ENNReal.ofReal (Real.exp (ξ (f a) ω - c))
  let M := fun (ω : Ω) => ∫⁻ a, q a * W a ω
  let R := ENNReal.ofReal (Real.exp z)
  have hc : Continuous f := continuous_frozenProfile η hd hv hl hJ hfin
  have hW : Measurable (Function.uncurry W) :=
    ENNReal.measurable_ofReal.comp (((Foundations.Law.measurable_eval hξ hc.measurable).sub_const c).exp)
  have hM : Measurable M :=
    ((hq.comp measurable_fst).mul hW).lintegral_prod_left'
  have hWR : R ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have htR : R ≠ ⊤ := ENNReal.ofReal_ne_top
  change (∫⁻ ω, min 1 (M ω / R) ∂P) =
    ∫⁻ a, q a * ∫⁻ ω, W 0 ω / max R (∫⁻ u, q (a + u) * W u ω) ∂P
  calc
    _ = ∫⁻ ω, M ω / max R (M ω) ∂P := by
      exact lintegral_congr_ae (hmass.mono fun ω hω => min_one_div hω hWR htR)
    _ = ∫⁻ a, q a * ∫⁻ ω, W a ω / max R (M ω) ∂P := by
      have hF : Measurable fun p : (Fin n → Plane) × Ω =>
          q p.1 * (W p.1 p.2 / max R (M p.2)) :=
        (hq.comp measurable_fst).mul (hW.div (measurable_const.max (hM.comp measurable_snd)))
      have he := lintegral_lintegral_swap (μ := volume) (ν := P)
        (f := fun a ω => q a * (W a ω / max R (M ω))) hF.aemeasurable
      calc
        _ = ∫⁻ ω, (∫⁻ a, q a * (W a ω / max R (M ω))) ∂P := by
          apply lintegral_congr
          intro ω
          simp only [ENNReal.div_eq_inv_mul]
          have hme : Measurable (fun a => q a * W a ω) := hq.mul (hW.of_uncurry_right (y := ω))
          change (max R (M ω))⁻¹ * (∫⁻ a, q a * W a ω) = _
          rw [← lintegral_const_mul _ hme]
          exact lintegral_congr fun _ => by ac_rfl
        _ = ∫⁻ a, (∫⁻ ω, q a * (W a ω / max R (M ω)) ∂P) := he.symm
        _ = _ := lintegral_congr fun a => lintegral_const_mul _
          ((hW.of_uncurry_left (x := a)).div (measurable_const.max hM))
    _ = _ := by
      apply lintegral_congr
      intro a
      obtain ⟨g, hg, ha⟩ := hshift a
      let S := spaceTimeShift l 0 g
      let ξ' := mapNoise (l' := l) S 1 ξ
      obtain ⟨hSm, hS⟩ := (spaceTimeMaps l hl).1 0 g hg
      have hξ' : IsWhiteNoise l ξ' P :=
        (mapNoise_isWhiteNoise l l S 1 hSm one_ne_zero (by simpa using hS) Ω P ξ hξ).1
      have hp (u : Fin n → Plane) : noisePullback l l S 1 (f (a + u)) = f u :=
        frozenProfile_pullback η hd hv hl hJ hfin a u g hg ha
      have hW' (u : Fin n → Plane) (ω : Ω) :
          ENNReal.ofReal (Real.exp (ξ' (f (a + u)) ω - c)) = W u ω := by
        change ENNReal.ofReal (Real.exp (ξ (noisePullback l l S 1 (f (a + u))) ω - c)) = _
        rw [hp]
      let μ := volume.withDensity (fun u => q (a + u))
      have hq' : Measurable (fun u => q (a + u)) := hq.comp (measurable_const.add measurable_id)
      have : IsProbabilityMeasure μ := ⟨by
        rw [show μ = volume.withDensity (fun u => q (a + u)) from rfl, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ, lintegral_add_left_eq_self q a, hq1]⟩
      have hm (ω : Ω) : M ω = ∫⁻ u, ENNReal.ofReal (Real.exp (ξ (f (a + u)) ω - c)) ∂μ := by
        change M ω = ∫⁻ u, W (a + u) ω ∂(volume.withDensity (fun u => q (a + u)))
        have hme : Measurable (fun u => W (a + u) ω) :=
          hW.of_uncurry_right.comp (measurable_const.add measurable_id)
        rw [lintegral_withDensity_eq_lintegral_mul volume hq' hme]
        exact (lintegral_add_left_eq_self (fun u => q u * W u ω) a).symm
      have hk : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ => p.1 / max R p.2) :=
        measurable_fst.div (measurable_const.max measurable_snd)
      have hfa : Measurable (fun u => f (a + u)) :=
        hc.measurable.comp (measurable_const.add measurable_id)
      have law := lintegral_weight_mass_eq hξ hξ' μ hfa (f (a + 0)) c hk
      have hm' (ω : Ω) : (∫⁻ u, W u ω ∂μ) = ∫⁻ u, q (a + u) * W u ω :=
        lintegral_withDensity_eq_lintegral_mul volume hq' hW.of_uncurry_right
      apply congrArg (q a * ·)
      calc
        _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ (f (a + 0)) ω - c)) /
            max R (∫⁻ u, ENNReal.ofReal (Real.exp (ξ (f (a + u)) ω - c)) ∂μ) ∂P := by
              simp only [← hm, add_zero, W]
        _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ' (f (a + 0)) ω - c)) /
            max R (∫⁻ u, ENNReal.ofReal (Real.exp (ξ' (f (a + u)) ω - c)) ∂μ) ∂P := law
        _ = _ := by simp only [hW', hm']

end

end KPZ.TailsHeight
