module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Statements.Sec10.BoundedInput
import KPZ.Proofs.Sec08.BoundedInput
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Sec06.Covariance.Units

/-!
# The moment bound of Lemma 4.3 from an independent stationary start, in a window `𝔉(C₀)`

Source: `paper-shf/sections/04-stationary.tex:76-80` (proof of Lemma 4.3 `l.unif`), used in
Steps 1-2 of the proof of Proposition 5.3 (`05-coupling.tex:89-91`: "by (e.unif.M) it is
bounded in `L²`").

`start_increment_bound` is `KPZ.SHF.UniformBoundsProof.smoothed_increment_bound` (window `𝔉(1)`,
a stationary solution) with two changes, and the same proof (the unit `a = min(√b, 1)`,
[ALstrong, Lemma 4.7] = `KPZ.boundedStationaryInput`): the window is `𝔉(C₀)` for any `C₀ ≥ 1`,
and the height is the flow `flow 0 t H₀` of any start `H₀` with a stationary law, independent of
the noise after time `0`. The first change serves the equation in the original units of a
general `θ` (`ε e^{2π/v} = R_*(θ)` lies in `𝔉(1 + |log R_*|/(2π))`); the second serves both
futures of Corollary 4.2, which start from the same `H₀` and are driven by two noises.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

open UniformBoundsProof Foundations

/-- **The increment bound from a stationary start** (`04-stationary.tex:76-80`): for
`b ∈ [B⁻¹, B]`, `t ∈ [0, B]`, `|y| ≤ B`, `‖F_b(flow 0 t H₀, y) - F_1(H₀, 0)‖_p ≤ K`, uniformly in
the window `𝔉(C₀)`, `8 ≤ l < ∞`, the start of stationary law independent of the noise after `0`. -/
public theorem start_increment_bound (η : Mollifier) {C₀ B p : ℝ} (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B)
    (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ H₀ : Ω → Height, Measurable H₀ → P.map H₀ = μ →
      Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P →
    ∀ (b t : ℝ) (y : Plane), B⁻¹ ≤ b → b ≤ B → 0 ≤ t → t ≤ B → ‖y‖ ≤ B →
      eLpNorm (fun ω => smoothedHeight b (flow η d v ξ 0 t (H₀ ω) ω) y -
        smoothedHeight 1 (H₀ ω) 0) (ENNReal.ofReal p) P ≤ ENNReal.ofReal K := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨CS, hCS, hT⟩ := KPZ.boundedStationaryInput η C₀ p hC₀ (by linarith)
  obtain ⟨D, hD, hmain⟩ := hT (B ^ 2) (one_le_pow₀ hB)
  refine ⟨D + CS * (B ^ 2) ^ (3 / 4 : ℝ) + D, by positivity, ?_⟩
  intro d v hw l hl8 hlt hdl Ω _ P _ ξ hξ μ hμ H₀ hH₀m hmap hind b t y hb hbB ht htB hy
  obtain ⟨ha, ha1, hBa, hb'1, hb'B, hc1, hcB, -⟩ := unit_facts hB hb hbB
  set a := min (Real.sqrt b) 1 with ha_def
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl8
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hb0 : 0 < b := (inv_pos.mpr hB0).trans_le hb
  -- the noise, the start and the law in the unit `a`
  let F : Height → Height := fun g => g.comp ⟨fun x => a • x, continuous_const_smul a⟩
  have hF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  let L := l / ENNReal.ofReal a
  let ξ' : NoiseSpace L → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  obtain ⟨hS, hmapS⟩ := (spaceTimeMaps l hl0).2.2 a ha
  have hN := mapNoise_isWhiteNoise l L _ _ hS (by positivity) hmapS Ω P ξ hξ.toIsWhiteNoise
  have hξ' : IsRegularWhiteNoise L ξ' P := hN.2.1 hξ
  have hlL : l ≤ L := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr ha1)
  have hL8 : 8 ≤ L := hl8.trans hlL
  have hLt : L < ⊤ := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  have hdL : ENNReal.ofReal (d / a) ≤ L := by
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  have hw' : Window C₀ (d / a) v := hw.div_left ha ha1
  have hμ' : IsStationaryLaw η (d / a) v L (μ.map F) :=
    stationaryUnits η d v l hd hv.le hdl hlt μ hμ a ha
  let H₁ : Ω → Height := fun ω => F (H₀ ω)
  have hH₁ : Measurable H₁ := hF.comp hH₀m
  have hmap' : P.map H₁ = μ.map F := by
    rw [← hmap, Measure.map_map hF hH₀m]
    rfl
  have hpre : spaceTimeUnitChange a ⁻¹' (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) =
      Ici 0 ×ˢ univ := by
    ext q
    simp only [spaceTimeUnitChange, mem_preimage, mem_prod, mem_Ici, mem_univ, and_true]
    exact div_nonneg_iff.trans ⟨fun h => h.elim (·.1) fun h' =>
      absurd h'.2 (not_le.mpr (by positivity)), fun h => Or.inl ⟨h, by positivity⟩⟩
  have hind' : Indep (MeasurableSpace.comap H₁ inferInstance)
      (noiseSigma ξ' (Ici 0 ×ˢ univ)) P := by
    have h₁ : MeasurableSpace.comap H₁ inferInstance ≤
        MeasurableSpace.comap H₀ inferInstance := by
      rw [show H₁ = F ∘ H₀ from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hF.comap_le
    have h₂ : noiseSigma ξ' (Ici 0 ×ˢ univ) ≤ noiseSigma ξ (Ici 0 ×ˢ univ) := by
      have := hN.2.2 (Ici 0 ×ˢ univ)
      rwa [hpre] at this
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind h₁) h₂
  obtain ⟨hsup, hU⟩ := hmain L hL8 hLt Ω P ξ' hξ' (d / a) v hw' hdL (μ.map F) hμ' H₁ hH₁ hmap'
    hind'
  -- the pieces
  have hta : 0 ≤ t / a ^ 2 := by positivity
  have htaB : t / a ^ 2 ≤ B ^ 2 := by
    calc t / a ^ 2 = t * (1 / a ^ 2) := by ring
      _ ≤ B * B := mul_le_mul htB hcB (zero_le_one.trans hc1) hB0.le
      _ = B ^ 2 := by ring
  have hya : ‖a⁻¹ • y‖ ≤ B ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), sq]
    exact mul_le_mul (inv_le_of_inv_le₀ hB0 hBa) hy (norm_nonneg _) hB0.le
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hbB2 : b / a ^ 2 ≤ B ^ 2 := hb'B.trans (le_self_pow₀ hB two_ne_zero)
  have hcB2 : 1 / a ^ 2 ≤ B ^ 2 := hcB.trans (le_self_pow₀ hB two_ne_zero)
  have h₁ := (hU (t / a ^ 2) (b / a ^ 2) ⟨hta, htaB⟩ ⟨hb'1, hbB2⟩ (a⁻¹ • y)).2.1
  have h₃ := (hU 0 (1 / a ^ 2) ⟨le_rfl, by positivity⟩ ⟨hc1, hcB2⟩ 0).2.1
  have h₂ := (hsup (B ^ 2) hB2).2
  set U₁ : Ω → ℝ := fun ω => smoothedHeight (b / a ^ 2)
    (flow η (d / a) v ξ' 0 (t / a ^ 2) (H₁ ω) ω) (a⁻¹ • y) - smoothedHeight 1 (H₁ ω) (a⁻¹ • y)
  set U₂ : Ω → ℝ := fun ω => smoothedHeight (1 / a ^ 2)
    (flow η (d / a) v ξ' 0 0 (H₁ ω) ω) 0 - smoothedHeight 1 (H₁ ω) 0
  set V : Ω → ℝ := fun ω => smoothedHeight 1 (H₁ ω) (a⁻¹ • y) - smoothedHeight 1 (H₁ ω) 0
  -- measurability
  have hsm := Foundations.maximiserMeasurable.1
  have hsH {G : Ω → Height} (hG : Measurable G) (c : ℝ) (z : Plane) :
      Measurable fun ω => smoothedHeight c (G ω) z :=
    hsm.comp ((measurable_const.prodMk hG).prodMk measurable_const)
  have hVm : AEStronglyMeasurable V P := ((hsH hH₁ _ _).sub (hsH hH₁ _ _)).aestronglyMeasurable
  have hV : eLpNorm V (ENNReal.ofReal p) P ≤ ENNReal.ofReal (CS * (B ^ 2) ^ (3 / 4 : ℝ)) := by
    refine le_trans (eLpNorm_mono_enorm hVm fun ω => ?_) h₂
    rw [Real.enorm_eq_ofReal_abs, enorm_eq_self]
    exact le_iSup_of_le (⟨a⁻¹ • y, hya⟩ : {x : Plane // ‖x‖ ≤ B ^ 2}) le_rfl
  -- the start is periodic
  have hper : ∀ᵐ ω ∂P, IsPeriodic l (H₀ ω) :=
    ae_of_ae_map hH₀m.aemeasurable (by rw [hmap]; exact hμ.2.1.mono fun _ h => h.1)
  -- the identity of the paper
  have hflow := (flowTransform η d v l hd hv.le hdl hlt Ω P ξ hξ 0 t ht).2.2 a ha
  have hae : (fun ω => smoothedHeight b (flow η d v ξ 0 t (H₀ ω) ω) y -
      smoothedHeight 1 (H₀ ω) 0) =ᵐ[P] U₁ + V - U₂ := by
    filter_upwards [hflow, hper] with ω hfω hp
    have he := hfω (H₀ ω) hp
    rw [zero_div] at he
    change flow η (d / a) v ξ' 0 (t / a ^ 2) (H₁ ω) ω = F (flow η d v ξ 0 t (H₀ ω) ω) at he
    have e₁ := CovarianceExpansion.smooth_rescale ha hb0 (flow η d v ξ 0 t (H₀ ω) ω) (a⁻¹ • y)
    rw [smul_inv_smul₀ ha.ne'] at e₁
    have e₂ := CovarianceExpansion.smooth_rescale ha one_pos (H₀ ω) 0
    rw [smul_zero] at e₂
    have e₃ := FlowProof.flow_diagonal (η := η) (d := d / a) (v := v) ξ' 0 (H₁ ω) ω
    have e₄ : smoothedHeight b (flow η d v ξ 0 t (H₀ ω) ω) y = smoothedHeight (b / a ^ 2)
        (flow η (d / a) v ξ' 0 (t / a ^ 2) (H₁ ω) ω) (a⁻¹ • y) := by
      rw [e₁, he]
      rfl
    have e₅ : smoothedHeight 1 (H₀ ω) 0 = smoothedHeight (1 / a ^ 2)
        (flow η (d / a) v ξ' 0 0 (H₁ ω) ω) 0 := by
      rw [e₂, e₃]
      rfl
    simp only [Pi.add_apply, Pi.sub_apply, U₁, U₂, V, e₄, e₅]
    ring
  rw [eLpNorm_congr_ae hae]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  calc eLpNorm (U₁ + V - U₂) (ENNReal.ofReal p) P
      ≤ eLpNorm (U₁ + V) (ENNReal.ofReal p) P + eLpNorm U₂ (ENNReal.ofReal p) P :=
        eLpNorm_sub_le hp1
    _ ≤ (eLpNorm U₁ (ENNReal.ofReal p) P + eLpNorm V (ENNReal.ofReal p) P) +
          eLpNorm U₂ (ENNReal.ofReal p) P :=
        add_le_add_left (eLpNorm_add_le hp1) _
    _ ≤ (ENNReal.ofReal D + ENNReal.ofReal (CS * (B ^ 2) ^ (3 / 4 : ℝ))) + ENNReal.ofReal D :=
        add_le_add (add_le_add h₁ hV) h₃
    _ = ENNReal.ofReal (D + CS * (B ^ 2) ^ (3 / 4 : ℝ) + D) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hD.le (by positivity)]

end KPZ.SHF.MeasurementsProof
