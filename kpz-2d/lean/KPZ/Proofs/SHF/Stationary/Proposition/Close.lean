module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.JunctionStationary
import KPZ.Proofs.SHF.Stationary.Proposition.CloseForm
import KPZ.Proofs.SHF.Stationary.Proposition.CloseIndep
import KPZ.Proofs.SHF.Modulus.Kernel
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# (e.close): the measures are close to the removal expressions, uniformly

`04-stationary.tex:142-146`. For a stationary solution on a torus of side `L ≥ 8` with
`d = R_*(θ_*) e^{-2π/v}`, `v ≤ 1`, times `s`, `t` with `3ς/2 ≤ t - s`, `ς ≤ 2`, and `g ≥ 0`
continuous with compact support, Corollary 3.3(ii) at the time `s` bounds the mean square distance
of `Ξ = ν_t(g)/Γ_ς` to `1` by `C/(1 + log(2/ς))`, with `Γ_ς = (ν_s •_ς 𝒵_{s+ς,t})(g)`; so
`P[|ν_t(g) - Γ_ς| > λ] ≤ P[Γ_ς > n] + (n/λ)² C/(1 + log(2/ς))` for `λ ≤ n` (`close_bound`).
The constant depends on `ρ` only.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

variable (η : Mollifier)

/-- The integral of a nonnegative compactly supported continuous function which is not zero is
positive and finite. -/
theorem lintegral_test_pos {g : C_c(Plane, ℝ)} (hg : ∀ x, 0 ≤ g x) (hg0 : g ≠ 0) :
    0 < ∫⁻ y, ENNReal.ofReal (g y) ∧ ∫⁻ y, ENNReal.ofReal (g y) < ⊤ := by
  have hi : Integrable g := (map_continuous g).integrable_of_hasCompactSupport g.hasCompactSupport
  refine ⟨?_, hi.lintegral_lt_top⟩
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (CompactlySupportedContinuousMap.ext h)
  have hpos := (map_continuous g).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) g.hasCompactSupport hg hx
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg)
    (map_continuous g).aestronglyMeasurable] at hpos
  exact pos_iff_ne_zero.2 fun h => by simp [h] at hpos

/-- The real inequality behind (e.close): if `0 < B ≤ n` and `λ < |A - B|`, then
`λ²/n² ≤ (A/B - 1)²`. -/
theorem close_real {A B lam n : ℝ} (hB : 0 < B) (hBn : B ≤ n) (hlam : 0 < lam)
    (h : lam < |A - B|) : lam ^ 2 / n ^ 2 ≤ (A / B - 1) ^ 2 := by
  have hn : 0 < n := hB.trans_le hBn
  have e : A / B - 1 = (A - B) / B := by field_simp
  have h2 : lam ^ 2 < (A - B) ^ 2 := by
    rw [← sq_abs (A - B)]
    exact pow_lt_pow_left₀ h hlam.le two_ne_zero
  rw [e, div_pow]
  calc lam ^ 2 / n ^ 2 ≤ (A - B) ^ 2 / n ^ 2 := by gcongr
    _ ≤ (A - B) ^ 2 / B ^ 2 := by gcongr

/-- **(e.close)** for a stationary solution. See the module docstring. -/
public theorem close_bound : ∃ C : ℝ, 0 < C ∧ ∀ (v L : ℝ), 0 < v → v ≤ 1 → 8 ≤ L →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace (ENNReal.ofReal L) → Ω → ℝ) (H : ℝ → Ω → Height),
      IsRegularWhiteNoise (ENNReal.ofReal L) ξ P →
      IsStationarySolution η (refCutoff v) v ξ P H →
    ∀ (R s ς t : ℝ), 0 < ς → ς ≤ 2 → 3 * ς / 2 ≤ t - s →
    ∀ g : C_c(Plane, ℝ), (∀ x, 0 ≤ g x) → ∀ lam n : ℝ, 0 < lam → lam ≤ n →
      P {ω | lam < |measurePairing (heightMeasure H R t ω) g -
        (∫⁻ y, ENNReal.ofReal (g y) ∂(heatJoin (heightMeasure H R s ω) ς
          (kernelFlow η (refCutoff v) v ξ (s + ς) t ω))).toReal|} ≤
      P {ω | ENNReal.ofReal n < ∫⁻ y, ENNReal.ofReal (g y) ∂(heatJoin (heightMeasure H R s ω) ς
          (kernelFlow η (refCutoff v) v ξ (s + ς) t ω))} +
        ENNReal.ofReal (n ^ 2 / lam ^ 2 * (C / (1 + Real.log (2 / ς)))) := by
  obtain ⟨C, hC, hmain⟩ := junction_starts_partStationary η 1 le_rfl 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro v L hv hv1 hL Ω mΩ P _ ξ H hξ hH R s ς t hς hς2 hst g hg lam n hlam hn
  have hd : 0 < refCutoff v := Real.exp_pos _
  have hd1 : refCutoff v < 1 := by
    rw [refCutoff, Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos Real.two_pi_pos hv
  have hl8 : 8 ≤ ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hL
  have hlt : ENNReal.ofReal L < ⊤ := ENNReal.ofReal_lt_top
  have hl0 : 0 < ENNReal.ofReal L := lt_of_lt_of_le (by norm_num) hl8
  have hdl : ENNReal.ofReal (refCutoff v) ≤ ENNReal.ofReal L :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hW : Window 1 (refCutoff v) v := by
    refine ⟨hd, hv, hv1, ?_⟩
    have e : Real.log (1 / refCutoff v) = 2 * Real.pi / v := by
      rw [one_div, Real.log_inv, refCutoff, Real.log_exp, neg_neg]
    rw [e]
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    linarith
  have hst' : s + ς < t := by linarith
  have hlog : 0 < 1 + Real.log (2 / ς) := by
    have : 0 ≤ Real.log (2 / ς) := Real.log_nonneg (by rw [le_div_iff₀ hς]; linarith)
    linarith
  set Γ : Ω → ℝ≥0∞ := fun ω => ∫⁻ y, ENNReal.ofReal (g y) ∂(heatJoin (heightMeasure H R s ω) ς
    (kernelFlow η (refCutoff v) v ξ (s + ς) t ω)) with hΓ
  -- the trivial case `g = 0`
  by_cases hg0 : g = 0
  · have : {ω | lam < |measurePairing (heightMeasure H R t ω) g - (Γ ω).toReal|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      simp [hΓ, hg0, measurePairing, hlam.le]
    rw [this, measure_empty]
    exact bot_le
  obtain ⟨hgpos, hgtop⟩ := lintegral_test_pos hg hg0
  have hgm : Measurable fun y => ENNReal.ofReal (g y) :=
    ENNReal.measurable_ofReal.comp (map_continuous g).measurable
  -- the σ-field `𝓗`
  set u := s - ς / 2
  set w := s + 3 * ς / 2
  obtain ⟨φ, hφ, he⟩ := hH.past u
  have hcm : Measurable fun ω => center (ENNReal.ofReal L) (H u ω) :=
    (Foundations.StationaryProof.measurable_center hl0 hlt).comp (hH.measurable u)
  let 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ} :=
    ⟨noiseSigma ξ ((Icc u w)ᶜ ×ˢ univ) ⊔
      MeasurableSpace.comap (fun ω => center (ENNReal.ofReal L) (H u ω)) inferInstance,
      sup_le (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) hcm.comap_le⟩
  have h1 : Measurable[𝓗.1] (fun ω => center (ENNReal.ofReal L) (H u ω)) :=
    (comap_measurable _).mono le_sup_right le_rfl
  have h2 : Measurable[𝓗.1.prod inferInstance]
      (Function.uncurry fun (_ : Ω) (y : Plane) => ENNReal.ofReal (g y)) :=
    hgm.comp (@measurable_snd Ω Plane 𝓗.1 _)
  have h3 : noiseSigma ξ ((Icc u w)ᶜ ×ˢ univ) ≤ 𝓗.1 := le_sup_left
  have h4 : Indep 𝓗.1 (noiseSigma ξ (Icc u w ×ˢ univ)) P :=
    indep_sup_of_ae_eq (hφ.mono (noiseSigma_Iic_le u w) le_rfl) he
      (indep_window hξ.toIsWhiteNoise u w)
  have key := (hmain (refCutoff v) v hW (ENNReal.ofReal L) hl8 hlt hdl Ω P ξ hξ H hH ς s t hς hς2 hst
    (fun _ y => ENNReal.ofReal (g y)) (hgm.comp measurable_snd)
    (Filter.Eventually.of_forall fun _ => ⟨hgpos, hgtop⟩) 𝓗 h1 h2 h3 h4 univ
    MeasurableSet.univ).1
  rw [Measure.restrict_univ, measure_univ, mul_one] at key
  -- the ratio in terms of the measures
  have hK := ModulusProof.measurable_transitionKernel (η := η) (P := P) hd hv.le hdl
    hξ.toIsWhiteNoise (measurableSet_Icc (a := s + ς) (b := t)) hst'
  set num : Ω → ℝ≥0∞ := fun ω => ∫⁻ y, ENNReal.ofReal (Real.exp (H t ω y)) * ENNReal.ofReal (g y)
  set den : Ω → ℝ≥0∞ := fun ω => ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (H s ω x)) *
    ENNReal.ofReal (heatKernel ς (x' - x)) *
      transitionKernel η (refCutoff v) v ξ (Icc (s + ς) t) (s + ς) t x' y ω) *
        ENNReal.ofReal (g y)
  have hnum : Measurable num := measurable_numerator hH.measurable t hgm
  have hden : Measurable den := measurable_denominator hH.measurable s ς
    (K := fun x' y ω => transitionKernel η (refCutoff v) v ξ (Icc (s + ς) t) (s + ς) t x' y ω)
    hK hgm
  set c : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-smoothedHeight (R ^ 2) (H 0 ω) 0))
  have hc0 : ∀ ω, c ω ≠ 0 := fun ω => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hctop : ∀ ω, c ω ≠ ⊤ := fun ω => ENNReal.ofReal_ne_top
  have ha : ∀ ω, ∫⁻ y, ENNReal.ofReal (g y) ∂(heightMeasure H R t ω) = c ω * num ω :=
    fun ω => lintegral_heightMeasure H R t ω hgm
  have hb : ∀ ω, Γ ω = c ω * den ω := fun ω =>
    lintegral_heatJoin_heightMeasure H R s ω (ModulusProof.measurable_slice_three hK ω) hgm ς
  -- the pairing of `ν_t` as a lower integral
  have hlf : ∀ ω, IsLocallyFiniteMeasure (heightMeasure H R t ω) := fun ω =>
    IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)
  have hpair : ∀ ω, measurePairing (heightMeasure H R t ω) g =
      (∫⁻ y, ENNReal.ofReal (g y) ∂(heightMeasure H R t ω)).toReal := fun ω =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg)
      (map_continuous g).aestronglyMeasurable
  have hafin : ∀ ω, ∫⁻ y, ENNReal.ofReal (g y) ∂(heightMeasure H R t ω) ≠ ⊤ := fun ω =>
    ((map_continuous g).integrable_of_hasCompactSupport (μ := heightMeasure H R t ω)
      g.hasCompactSupport).lintegral_lt_top.ne
  -- Markov
  set X : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (((num ω / den ω).toReal - 1) ^ 2)
  have hX : Measurable X :=
    ENNReal.measurable_ofReal.comp (((hnum.div hden).ennreal_toReal.sub_const 1).pow_const 2)
  have hn0 : 0 < n := hlam.trans_le hn
  have hq : 0 < lam ^ 2 / n ^ 2 := by positivity
  have hsub : {ω | lam < |measurePairing (heightMeasure H R t ω) g - (Γ ω).toReal|} ⊆
      {ω | ENNReal.ofReal n < Γ ω} ∪ {ω | ENNReal.ofReal (lam ^ 2 / n ^ 2) ≤ X ω} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_cases hbn : ENNReal.ofReal n < Γ ω
    · exact Or.inl hbn
    right
    simp only [mem_ofPred_eq, X]
    push Not at hbn
    have hbtop : Γ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbn
    have hratio : num ω / den ω = (c ω * num ω) / (c ω * den ω) :=
      (ENNReal.mul_div_mul_left _ _ (hc0 ω) (hctop ω)).symm
    rw [hpair, ha, hb] at hω
    rw [hratio]
    rw [hb] at hbn hbtop
    by_cases hb0 : c ω * den ω = 0
    · rw [hb0, ENNReal.toReal_zero, sub_zero] at hω
      have ha0 : c ω * num ω ≠ 0 := by
        intro h
        rw [h, ENNReal.toReal_zero, abs_zero] at hω
        exact absurd hω (not_lt.2 hlam.le)
      rw [hb0, ENNReal.div_zero ha0, ENNReal.toReal_top, zero_sub, neg_one_sq]
      refine ENNReal.ofReal_le_ofReal ((div_le_one (by positivity)).2 ?_)
      exact pow_le_pow_left₀ hlam.le hn 2
    · rw [ENNReal.toReal_div]
      refine ENNReal.ofReal_le_ofReal (close_real ?_ ?_ hlam hω)
      · exact ENNReal.toReal_pos hb0 hbtop
      · exact ENNReal.toReal_le_of_le_ofReal (hlam.le.trans hn) hbn
  have hmk := meas_ge_le_lintegral_div (μ := P) hX.aemeasurable (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top
  have hXint : ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal (C / (1 + Real.log (2 / ς))) := key
  calc P {ω | lam < |measurePairing (heightMeasure H R t ω) g - (Γ ω).toReal|}
      ≤ P ({ω | ENNReal.ofReal n < Γ ω} ∪ {ω | ENNReal.ofReal (lam ^ 2 / n ^ 2) ≤ X ω}) :=
        measure_mono hsub
    _ ≤ P {ω | ENNReal.ofReal n < Γ ω} + P {ω | ENNReal.ofReal (lam ^ 2 / n ^ 2) ≤ X ω} :=
        measure_union_le _ _
    _ ≤ P {ω | ENNReal.ofReal n < Γ ω} +
        ENNReal.ofReal (C / (1 + Real.log (2 / ς))) / ENNReal.ofReal (lam ^ 2 / n ^ 2) := by
        gcongr
        exact hmk.trans (by gcongr)
    _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos hq]
        congr 2
        field_simp

end KPZ.SHF.StationaryProof
