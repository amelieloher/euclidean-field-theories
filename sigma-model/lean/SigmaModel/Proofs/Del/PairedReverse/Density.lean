module

public import SigmaModel.Proofs.Del.PairedReverse.Step

/-!
# Assembly of p.del.reverse
The transported density is bounded by the oscillation of its exponent. P2:L3800-3808.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelPairedReverse

theorem lintegral_cut {Ω : Type*} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J]
    {ψ : Ω → ℝ} (hψ : Measurable ψ) (h0 : ∀ z, 0 ≤ ψ z) (h1 : ∀ z, ψ z ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (ψ z) ∂J = ENNReal.ofReal (∫ z, ψ z ∂J) := by
  rw [ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall h0)]
  refine Integrable.of_bound hψ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (h0 z)]
  exact h1 z

theorem first_marginal {Ω : Type*} [MeasurableSpace Ω] {J : Measure Ω}
    {ψ : Ω → ℝ} (h1 : ∀ z, ψ z ≤ 1) {Z : ℝ} (hZ : 0 < Z) :
    J.withDensity (fun z => ENNReal.ofReal (ψ z)/ENNReal.ofReal Z) ≤
      ENNReal.ofReal (1/Z) • J := by
  rw [← withDensity_const]
  refine withDensity_mono (Filter.Eventually.of_forall fun z => ?_)
  change ENNReal.ofReal (ψ z)/ENNReal.ofReal Z ≤ ENNReal.ofReal (1/Z)
  rw [← ENNReal.ofReal_div_of_pos hZ]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h1 z) hZ.le)

theorem second_marginal {Ω : Type*} [MeasurableSpace Ω] {J J' : Measure Ω}
    [IsProbabilityMeasure J] [IsProbabilityMeasure J'] {ψ E : Ω → ℝ} {move unmove : Ω → Ω}
    {Good : Set Ω} {ε Z₀ Z₁ : ℝ}
    (hψ : Measurable ψ) (h0 : ∀ z, 0 ≤ ψ z) (h1 : ∀ z, ψ z ≤ 1) (hE : Measurable E)
    (hm : Measurable move) (hu : Measurable unmove) (hmu : ∀ z, unmove (move z) = z)
    (hid : (J.withDensity (fun z => ENNReal.ofReal (ψ z))).map move =
      J'.withDensity (fun z => ENNReal.ofReal (ψ (unmove z)*Real.exp (E (unmove z)))))
    (hG : MeasurableSet Good) (hgood : ∀ᵐ z ∂J, z ∈ Good)
    (hosc : ∀ z z', 0 < ψ z → 0 < ψ z' → z ∈ Good → z' ∈ Good → |E z-E z'| ≤ ε)
    (hZ₀ : Z₀ = ∫ z, ψ z ∂J) (hZ₁ : Z₁ = ∫ z, ψ (unmove z) ∂J') (hp₀ : 0 < Z₀) (hp₁ : 0 < Z₁) :
    (J.withDensity (fun z => ENNReal.ofReal (ψ z)/ENNReal.ofReal Z₀)).map move ≤
      ENNReal.ofReal (Real.exp ε/Z₁) • J' := by
  have hψ' : Measurable (fun z => ψ (unmove z)) := hψ.comp hu
  have hE' : Measurable (fun z => E (unmove z)) := hE.comp hu
  have hdens : Measurable (fun z => ENNReal.ofReal (ψ (unmove z)*Real.exp (E (unmove z)))) :=
    (hψ'.mul hE'.exp).ennreal_ofReal
  -- almost every point with positive transported cut comes from a good point
  have hae : ∀ᵐ z ∂J', 0 < ψ (unmove z) → unmove z ∈ Good := by
    let N : Set Ω := unmove ⁻¹' Goodᶜ
    have hN : MeasurableSet N := hu hG.compl
    have hnull : (J.withDensity (fun z => ENNReal.ofReal (ψ z))).map move N = 0 := by
      rw [Measure.map_apply hm hN]
      have : move ⁻¹' N = Goodᶜ := by ext z; simp [N,hmu]
      rw [this]
      exact (withDensity_absolutelyContinuous _ _) (ae_iff.1 hgood)
    rw [hid,withDensity_apply_eq_zero hdens] at hnull
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull
    simp only [Set.mem_ofPred_eq,Classical.not_imp] at hz
    refine ⟨?_,hz.2⟩
    simp only [Set.mem_ofPred_eq,ne_eq,ENNReal.ofReal_eq_zero,not_le]
    exact mul_pos hz.1 (Real.exp_pos _)
  have hmass : ENNReal.ofReal Z₀ =
      ∫⁻ z, ENNReal.ofReal (ψ (unmove z)*Real.exp (E (unmove z))) ∂J' := by
    rw [hZ₀,← lintegral_cut hψ h0 h1]
    have h : (J.withDensity (fun z => ENNReal.ofReal (ψ z))).map move Set.univ =
        J'.withDensity (fun z => ENNReal.ofReal (ψ (unmove z)*Real.exp (E (unmove z))))
          Set.univ := by rw [hid]
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,Measure.restrict_univ] at h
    exact h
  have hbd : ∀ z, 0 < ψ z → z ∈ Good → Real.exp (E z) ≤ Real.exp ε*Z₀/Z₁ := by
    intro z hz hzG
    have h2 : ENNReal.ofReal (Real.exp (E z-ε)*Z₁) ≤ ENNReal.ofReal Z₀ := by
      rw [hmass,ENNReal.ofReal_mul (Real.exp_pos _).le,hZ₁,
        ← lintegral_cut hψ' (fun _ => h0 _) (fun _ => h1 _),
        ← lintegral_const_mul _ hψ'.ennreal_ofReal]
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with y hy
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      rcases (h0 (unmove y)).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.le
        have := (abs_le.1 (hosc z (unmove y) hz h hzG (hy h))).2
        linarith
    rw [ENNReal.ofReal_le_ofReal_iff hp₀.le,Real.exp_sub] at h2
    rw [le_div_iff₀ hp₁]
    have h3 := Real.exp_pos ε
    rw [div_mul_eq_mul_div,div_le_iff₀ h3] at h2
    linarith
  have hs : J.withDensity (fun z => ENNReal.ofReal (ψ z)/ENNReal.ofReal Z₀) =
      ENNReal.ofReal (1/Z₀) • J.withDensity (fun z => ENNReal.ofReal (ψ z)) := by
    rw [← withDensity_smul _ hψ.ennreal_ofReal]
    congr 1
    funext z
    rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_div_of_pos hp₀,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hs,Measure.map_smul _ hm.aemeasurable,hid,← withDensity_smul _ hdens,← withDensity_const]
  refine withDensity_mono ?_
  filter_upwards [hae] with z hz
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rcases (h0 (unmove z)).eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · have h2 := hbd _ h (hz h)
    calc 1/Z₀*(ψ (unmove z)*Real.exp (E (unmove z))) ≤
        1/Z₀*(1*(Real.exp ε*Z₀/Z₁)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (h1 _) h2 (Real.exp_pos _).le zero_le_one
      _ = Real.exp ε/Z₁ := by field_simp

end SigmaModel.DelPairedReverse
