module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec09a.Tails
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.TailsMax
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF
import KPZ.Proofs.Sec09a.NewMax.Median
import KPZ.Proofs.Sec09a.NewMax.Growth
import KPZ.Proofs.Sec09a.NewMax.Attach

/-!
# Lemma 9.9: high values at a new maximum

Proof as in the paper. Let `h = Â(s) ≥ (s/4)^δ` and `m` a median of `𝔉_s`; it exists with
`m ≤ E 𝔉_s` because the distribution function is `𝒩 ∘ g` with `g` concave
(`ConcavityTails.partMax`), and `m ≥ E 𝔉_s - 2 sd[𝔉_s] ≥ γ̄s - 3h` by Chebyshev. We find
`θ ∈ (0, 1/4]` independent of `s` and `z` with `P[𝔉_s > m + θh] ≥ θ`: if `A(s) ≥ h/3` by the
interval bound of `ConcavityTails.partHeight`; otherwise `m ≤ E 𝔉_s = γ̄s - h + 1`, and the
attachment step (`ShortAttachment` with `θ = 1/32`, `a = ⌊κs⌋`, then `ExponentialTail.partA`
with `λ = 1/2`) gives `P[𝔉_s ≥ γ̄s - h/4] ≥ c₁`. Then `NormalScore.partA` with `u = 3 + z`.

The hypotheses `h6`, `h7` (the parts (b) of Lemma 9.2 and Lemma 9.1) are not needed, as in the
paper's proof of this lemma.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The last step: from `P[Y > m + θh] ≥ θ` and `m ≥ γ - 3h`, `NormalScore.partA` at `u = 3 + z`. -/
private theorem finalStep (h4 : NormalScore.partA.Stmt) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y) (g : ℝ → ℝ)
    (hg : ConcaveOn ℝ Set.univ g)
    (hcdf : ∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x)) (m : ℝ)
    (hm1 : 1 / 2 ≤ P.real {ω | Y ω ≤ m}) (hm2 : 1 / 2 ≤ P.real {ω | m ≤ Y ω})
    (γ h θ u₀ z : ℝ) (hh : 0 < h) (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hz : 0 ≤ z)
    (hu₀ : cdf (gaussianReal 0 1) u₀ = 1 - θ) (hmγ : γ - 3 * h ≤ m)
    (hkey : θ ≤ P.real {ω | m + θ * h < Y ω}) :
    1 - cdf (gaussianReal 0 1) (u₀ * (3 + z) / θ) ≤ P.real {ω | γ + z * h ≤ Y ω} := by
  have hθh : 0 < θ * h := mul_pos hθ0 hh
  have hmain := h4 Ω P Y hY g hg hcdf m hm1 hm2 m (m + θ * h) (m + (3 + z) * h) θ le_rfl
    (by linarith) (by nlinarith) hθ0 (by linarith) hkey u₀ (by rw [hu₀])
  have harg : u₀ * (m + (3 + z) * h - m) / (m + θ * h - m) = u₀ * (3 + z) / θ := by
    field_simp
    ring
  rw [harg] at hmain
  refine hmain.trans (measureReal_mono (fun ω hω => ?_))
  have hω' : m + (3 + z) * h < Y ω := hω
  show γ + z * h ≤ Y ω
  nlinarith

/-- **Lemma 9.9** (High values at a new maximum), from the statements it uses. -/
public theorem highValueAtNewMax_of (h1 : KPZ.Deficit.Stmt) (h2 : KPZ.ShortAttachment.Stmt)
    (h3 : KPZ.ExponentialTail.partA.Stmt) (h4 : KPZ.NormalScore.partA.Stmt)
    (h5 : KPZ.ConcavityTails.partHeight.Stmt) : KPZ.HighValueAtNewMax.Stmt := by
  intro η Cw hCw δ hδ hδ1 z hz
  obtain ⟨c₁, s₁, hc₁, HA⟩ := NewMax.newMax_attach h1 h2 h3 h5 η Cw hCw hδ
  obtain ⟨C₅, c₅, hC₅, hc₅, H5⟩ := h5
  set θ : ℝ := min (min (1 / 4) (1 / (24 * C₅))) c₁ with hθ
  have hθ0 : 0 < θ := lt_min (lt_min (by norm_num) (by positivity)) hc₁
  have hθ4 : θ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hθC : θ ≤ 1 / (24 * C₅) := (min_le_left _ _).trans (min_le_right _ _)
  have hθc : θ ≤ c₁ := min_le_right _ _
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, cdf (gaussianReal 0 1) u₀ = 1 - θ :=
    (Set.ext_iff.mp Ehrhard.EhrhardType.range_standardGaussian_cdf (1 - θ)).mpr
      ⟨by linarith, by linarith⟩
  set c : ℝ := 1 - cdf (gaussianReal 0 1) (u₀ * (3 + z) / θ) with hc
  have hc0 : 0 < c := by
    have := (Ehrhard.EhrhardType.standardGaussian_cdf_mem_Ioo (u₀ * (3 + z) / θ)).2
    rw [hc]; linarith
  set T : ℝ := max (24 * C₅) 4 with hT
  have hT0 : 0 ≤ T := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨c, max s₁ (4 * T ^ (1 / δ)), hc0, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs hmax
  have hd := hw.d_pos
  have hv := hw.v_pos
  obtain ⟨hs₁, hsT⟩ : s₁ ≤ s ∧ 4 * T ^ (1 / δ) ≤ s := max_le_iff.mp hs
  have hs4 : 4 ≤ s := hmax.1
  have hs4R : (4 : ℝ) ≤ s := by exact_mod_cast hs4
  have hs2 : (2 : ℝ) < s := by linarith
  have hmax' : ∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ s →
      hatGrowthSize η d v P ξ j / (j : ℝ) ^ δ ≤ hatGrowthSize η d v P ξ s / (s : ℝ) ^ δ :=
    hmax.2.2
  -- `h = Â(s)`
  have hge : ((s : ℝ) / 4) ^ δ ≤ hatGrowthSize η d v P ξ s :=
    NewMax.rpow_le_of_ratioMax hmax' (NewMax.one_le_hatGrowthSize η d v P ξ 4) hs4
  have hTh : T ≤ hatGrowthSize η d v P ξ s :=
    (NewMax.le_rpow_of_ge hδ hT0 hsT).trans hge
  have hh24 : 24 * C₅ ≤ hatGrowthSize η d v P ξ s := (le_max_left _ _).trans hTh
  have hh4 : 4 ≤ hatGrowthSize η d v P ξ s := (le_max_right _ _).trans hTh
  -- the height and its median
  have hY : Measurable (twoEndedHeight η d v ξ 0 s 0 0) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise 0 s
      (by linarith)).2.1 0 0
  have hL2 : MemLp (twoEndedHeight η d v ξ 0 s 0 0) 2 P :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise 0 s
      (by linarith) 0 0 2 (by simp)
  obtain ⟨g, hg, hcdf, hmean⟩ :=
    NewMax.normalScore_and_median_le_mean concavityTails_partMax η hd hv P ξ hξ hs2
  obtain ⟨m, hmle, hm1, hm2⟩ := NewMax.exists_median_le P hY hg hcdf hmean
  have hcheb := KPZ.sub_two_sd_le_of_median P hL2 hm1
  have hmγ : velocity η d v P ξ * s - 3 * hatGrowthSize η d v P ξ s ≤ m := by
    have e1 : meanHeight η d v P ξ s = ∫ ω, twoEndedHeight η d v ξ 0 s 0 0 ω ∂P := rfl
    have e2 : deficit η d v P ξ s = velocity η d v P ξ * s - meanHeight η d v P ξ s := rfl
    have e3 : twoEndedGrowthSize η d v P ξ s =
        1 + Real.sqrt (variance (twoEndedHeight η d v ξ 0 s 0 0) P) := rfl
    have l1 : twoEndedGrowthSize η d v P ξ s ≤ hatGrowthSize η d v P ξ s := le_max_left _ _
    have l2 : 1 + deficit η d v P ξ s ≤ hatGrowthSize η d v P ξ s := le_max_right _ _
    linarith
  have hkey : θ ≤ P.real {ω | m + θ * hatGrowthSize η d v P ξ s < twoEndedHeight η d v ξ 0 s 0 0 ω} := by
    by_cases hA : hatGrowthSize η d v P ξ s / 3 ≤ twoEndedGrowthSize η d v P ξ s
    · -- the interval bound
      obtain ⟨_, _, _, hint⟩ := H5 η d v ⊤ hd hv le_top Ω P ξ hξ 0 s (by linarith) 0 0
      have hI := hint m (m + θ * hatGrowthSize η d v P ξ s)
      rw [sub_zero] at hI
      have hAq : 1 ≤ twoEndedGrowthSize η d v P ξ s := by
        unfold twoEndedGrowthSize
        linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 s 0 0) P)]
      have hh0 : 0 ≤ hatGrowthSize η d v P ξ s := by linarith
      have hI' : P.real {ω | twoEndedHeight η d v ξ 0 s 0 0 ω ∈
          Set.Icc m (m + θ * hatGrowthSize η d v P ξ s)} ≤
          C₅ * (1 + (m + θ * hatGrowthSize η d v P ξ s - m)) /
            twoEndedGrowthSize η d v P ξ s := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        rwa [ENNReal.toReal_ofReal (by
          have : 0 ≤ θ * hatGrowthSize η d v P ξ s := mul_nonneg hθ0.le hh0
          have : 0 ≤ C₅ * (1 + (m + θ * hatGrowthSize η d v P ξ s - m)) := by
            apply mul_nonneg hC₅.le; linarith
          exact div_nonneg this (by linarith))] at this
      have hCθ : C₅ * θ ≤ 1 / 24 := by
        have := (le_div_iff₀ (by positivity : 0 < 24 * C₅)).mp hθC
        linarith
      have hbd : C₅ * (1 + (m + θ * hatGrowthSize η d v P ξ s - m)) /
          twoEndedGrowthSize η d v P ξ s ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : C₅ * θ * hatGrowthSize η d v P ξ s ≤ 1 / 24 * hatGrowthSize η d v P ξ s :=
          mul_le_mul_of_nonneg_right hCθ hh0
        have : C₅ * (1 + (m + θ * hatGrowthSize η d v P ξ s - m)) =
            C₅ + C₅ * θ * hatGrowthSize η d v P ξ s := by ring
        rw [this]
        linarith
      have hsub : {ω | m ≤ twoEndedHeight η d v ξ 0 s 0 0 ω} ⊆
          {ω | m + θ * hatGrowthSize η d v P ξ s < twoEndedHeight η d v ξ 0 s 0 0 ω} ∪
          {ω | twoEndedHeight η d v ξ 0 s 0 0 ω ∈
            Set.Icc m (m + θ * hatGrowthSize η d v P ξ s)} := by
        intro ω hω
        by_cases hlt : m + θ * hatGrowthSize η d v P ξ s < twoEndedHeight η d v ξ 0 s 0 0 ω
        · exact Or.inl hlt
        · exact Or.inr ⟨hω, not_lt.mp hlt⟩
      have h1 := measureReal_mono (μ := P) hsub
      have h2 := measureReal_union_le (μ := P)
        {ω | m + θ * hatGrowthSize η d v P ξ s < twoEndedHeight η d v ξ 0 s 0 0 ω}
        {ω | twoEndedHeight η d v ξ 0 s 0 0 ω ∈
            Set.Icc m (m + θ * hatGrowthSize η d v P ξ s)}
      linarith
    · -- the attachment
      have hAq : twoEndedGrowthSize η d v P ξ s < hatGrowthSize η d v P ξ s / 3 := not_le.mp hA
      have hD : hatGrowthSize η d v P ξ s = 1 + deficit η d v P ξ s := by
        unfold hatGrowthSize
        rcases le_total (twoEndedGrowthSize η d v P ξ s) (1 + deficit η d v P ξ s) with hle | hle
        · exact max_eq_right hle
        · exfalso
          have := max_eq_left hle
          unfold hatGrowthSize at hAq hh4
          linarith
      have e1 : meanHeight η d v P ξ s = ∫ ω, twoEndedHeight η d v ξ 0 s 0 0 ω ∂P := rfl
      have e2 : deficit η d v P ξ s = velocity η d v P ξ * s - meanHeight η d v P ξ s := rfl
      have hmle' : m ≤ velocity η d v P ξ * s - hatGrowthSize η d v P ξ s + 1 := by
        linarith
      have hHA := HA Ω P ξ hξ d v hw s hs₁ hmax
      have hh0 : 0 ≤ hatGrowthSize η d v P ξ s := by linarith
      have h1 : θ * hatGrowthSize η d v P ξ s ≤ 1 / 4 * hatGrowthSize η d v P ξ s :=
        mul_le_mul_of_nonneg_right hθ4 hh0
      refine hθc.trans (hHA.trans (measureReal_mono (fun ω hω => ?_)))
      have hω' : velocity η d v P ξ * s - hatGrowthSize η d v P ξ s / 4 ≤
          twoEndedHeight η d v ξ 0 s 0 0 ω := hω
      show m + θ * hatGrowthSize η d v P ξ s < _
      linarith
  exact finalStep h4 P _ hY g hg hcdf m hm1 hm2 _ _ θ u₀ z (by linarith) hθ0 hθ4 hz hu₀ hmγ hkey

end KPZ
