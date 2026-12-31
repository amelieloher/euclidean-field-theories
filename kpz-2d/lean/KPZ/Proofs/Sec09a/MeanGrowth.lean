module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec09a.Lower
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec09a.Tails
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Sec08.TailsMax
import KPZ.Proofs.Sec09a.Tails
import KPZ.Proofs.Sec09a.Tails.GaussianFacts
import KPZ.Proofs.Sec09a.NewMax.Median
import KPZ.Proofs.Sec09a.NewMax.Attach
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Gaussian.GaussianTail
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF

/-!
# Corollary 9.18: the mean and high values

Proof as in the paper. By (9.19) at `S = T` (`SizeGrows`), `Â(T) ≤ C₁A(T)`, hence
`𝖣(T) ≤ C₁A(T)`; `𝖣 ≥ -C` is `Deficit`. For `T ≥ T₀`, `SizeGrows` at `S = 2` gives
`A(T) ≥ c(T/2)^δ ≥ 8C₅`. A median `m` of `𝔉_T` with
`m ≥ E 𝔉_T - 2 sd[𝔉_T] ≥ γ̄T - (C₁+2)A(T)` exists, the interval bound of
`ConcavityTails.partHeight` gives `P[𝔉_T > m + θA(T)] ≥ θ`, and `NormalScore.partA` at the
levels `m`, `m + θA`, `m + (C₁+2+z)A` and the Gaussian tail bound `N̄(u) ≥ e^{-u²}/4` finish.

The hypothesis `HighValueAtNewMax` is not needed.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The interval bound turns `P[m ≤ Y] ≥ 1/2` into `P[Y > m + θA] ≥ θ`. -/
private theorem high_above_median {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (m A C₅ θ : ℝ)
    (hm2 : 1 / 2 ≤ P.real {ω | m ≤ Y ω}) (hC₅ : 0 < C₅) (hA : 8 * C₅ ≤ A) (hθ0 : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθC : θ ≤ 1 / (8 * C₅))
    (hint : ∀ a b : ℝ, P {ω | Y ω ∈ Set.Icc a b} ≤ ENNReal.ofReal (C₅ * (1 + (b - a)) / A)) :
    θ ≤ P.real {ω | m + θ * A < Y ω} := by
  have hh0 : 0 ≤ A := by linarith
  have hI := hint m (m + θ * A)
  have hnn : 0 ≤ C₅ * (1 + (m + θ * A - m)) / A := by
    apply div_nonneg _ hh0
    apply mul_nonneg hC₅.le
    have : 0 ≤ θ * A := mul_nonneg hθ0.le hh0
    linarith
  have hI' : P.real {ω | Y ω ∈ Set.Icc m (m + θ * A)} ≤ C₅ * (1 + (m + θ * A - m)) / A := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
    rwa [ENNReal.toReal_ofReal hnn] at this
  have hCθ : C₅ * θ ≤ 1 / 8 := by
    have := (le_div_iff₀ (by positivity : 0 < 8 * C₅)).mp hθC
    linarith
  have hbd : C₅ * (1 + (m + θ * A - m)) / A ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : C₅ * θ * A ≤ 1 / 8 * A := mul_le_mul_of_nonneg_right hCθ hh0
    have : C₅ * (1 + (m + θ * A - m)) = C₅ + C₅ * θ * A := by ring
    rw [this]
    linarith
  have hsub : {ω | m ≤ Y ω} ⊆ {ω | m + θ * A < Y ω} ∪ {ω | Y ω ∈ Set.Icc m (m + θ * A)} := by
    intro ω hω
    by_cases hlt : m + θ * A < Y ω
    · exact Or.inl hlt
    · exact Or.inr ⟨hω, not_lt.mp hlt⟩
  have h1 := measureReal_mono (μ := P) hsub
  have h2 := measureReal_union_le (μ := P) {ω | m + θ * A < Y ω}
    {ω | Y ω ∈ Set.Icc m (m + θ * A)}
  linarith

/-- The normal score and the Gaussian tail turn `P[Y > m + θA] ≥ θ` and `m ≥ γ - C'A` into
`P[Y > γ + zA] ≥ e^{-C(1+z)²}`. -/
private theorem high_values_step {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y) (g : ℝ → ℝ)
    (hg : ConcaveOn ℝ Set.univ g)
    (hcdf : ∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x)) (m : ℝ)
    (hm1 : 1 / 2 ≤ P.real {ω | Y ω ≤ m}) (hm2 : 1 / 2 ≤ P.real {ω | m ≤ Y ω})
    (γ A C' θ u₀ z Cb : ℝ) (hA : 0 < A) (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hz : 0 ≤ z)
    (hC' : 1 ≤ C') (hu₀0 : 0 ≤ u₀) (hu₀ : cdf (gaussianReal 0 1) u₀ = 1 - θ)
    (hmγ : γ - C' * A ≤ m) (hkey : θ ≤ P.real {ω | m + θ * A < Y ω})
    (hCb : (u₀ / θ) ^ 2 * C' ^ 2 + Real.log 4 ≤ Cb) :
    Real.exp (-(Cb * (1 + z) ^ 2)) ≤ P.real {ω | γ + z * A < Y ω} := by
  set K : ℝ := u₀ / θ with hK
  have hK0 : 0 ≤ K := div_nonneg hu₀0 hθ0.le
  have hθA : 0 < θ * A := mul_pos hθ0 hA
  have hmain := normalScore_partA Ω P Y hY g hg hcdf m hm1 hm2 m (m + θ * A) (m + (C' + z) * A) θ
    le_rfl (by linarith) (by nlinarith) hθ0 (by linarith) hkey u₀ (by rw [hu₀])
  have harg : u₀ * (m + (C' + z) * A - m) / (m + θ * A - m) = K * (C' + z) := by
    have : A ≠ 0 := hA.ne'
    rw [hK]
    field_simp
    ring
  rw [harg] at hmain
  have hsub2 : {ω | m + (C' + z) * A < Y ω} ⊆ {ω | γ + z * A < Y ω} := by
    intro ω hω
    have hω' : m + (C' + z) * A < Y ω := hω
    show γ + z * A < _
    nlinarith
  refine le_trans ?_ (hmain.trans (measureReal_mono hsub2))
  have htail := (Foundations.gaussianTail.2.1 (K * (C' + z)) (by positivity)).2
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hw2 : (K * (C' + z)) ^ 2 + Real.log 4 ≤ Cb * (1 + z) ^ 2 := by
    have h1 : C' + z ≤ C' * (1 + z) := by nlinarith
    have h2 : (K * (C' + z)) ^ 2 ≤ K ^ 2 * C' ^ 2 * (1 + z) ^ 2 := by
      have : K * (C' + z) ≤ K * (C' * (1 + z)) := mul_le_mul_of_nonneg_left h1 hK0
      have h3 := pow_le_pow_left₀ (by positivity) this 2
      calc (K * (C' + z)) ^ 2 ≤ (K * (C' * (1 + z))) ^ 2 := h3
        _ = K ^ 2 * C' ^ 2 * (1 + z) ^ 2 := by ring
    have h4 : 1 ≤ (1 + z) ^ 2 := by nlinarith
    have h5 : 0 ≤ Cb := le_trans (add_nonneg (by positivity) hlog4) hCb
    nlinarith
  calc Real.exp (-(Cb * (1 + z) ^ 2))
      ≤ Real.exp (-((K * (C' + z)) ^ 2 + Real.log 4)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(K * (C' + z)) ^ 2) / 4 := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4), Real.exp_log (by norm_num)]
        rw [div_eq_mul_inv]
    _ ≤ _ := htail

/-- Corollary 9.18 (The mean and high values), from the statements it uses. -/
public theorem meanAndHighValues_of (h1 : KPZ.SizeGrows.Stmt) :
    KPZ.MeanAndHighValues.Stmt := by
  intro η Cw hCw
  obtain ⟨δ, c, C₁, hδ, hδ1, hc, hC₁, H1⟩ := h1 η Cw hCw
  obtain ⟨C₀, hC₀, HD⟩ := KPZ.deficit_bounds η Cw hCw
  obtain ⟨C₅, c₅, hC₅, hc₅, H5⟩ := KPZ.concavityTails_partHeight
  set θ : ℝ := min (1 / 4) (1 / (8 * C₅)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθC : θ ≤ 1 / (8 * C₅) := min_le_right _ _
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, cdf (gaussianReal 0 1) u₀ = 1 - θ :=
    (Set.ext_iff.mp Ehrhard.EhrhardType.range_standardGaussian_cdf (1 - θ)).mpr
      ⟨by linarith, by linarith⟩
  have hu₀0 : 0 ≤ u₀ := by
    by_contra hneg
    have hlt : u₀ < 0 := not_le.mp hneg
    have := Tails.stdNormal_cdf_zero
    have hmono := (cdf (gaussianReal 0 1)).mono hlt.le
    linarith
  set K : ℝ := u₀ / θ with hK
  have hK0 : 0 ≤ K := div_nonneg hu₀0 hθ0.le
  set C' : ℝ := C₁ + 2 with hC'
  have hC'1 : 1 ≤ C' := by linarith
  refine ⟨max (max C₁ C₀) (K ^ 2 * C' ^ 2 + Real.log 4),
    max 3 (2 * (8 * C₅ / c) ^ δ⁻¹), lt_max_of_lt_left (lt_max_of_lt_left hC₁), ?_⟩
  intro Ω _ P _ ξ hξ d v hw T hT
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hT0 : T ≠ 0 := by linarith
  have hA1 : ∀ S : ℝ, 1 ≤ twoEndedGrowthSize η d v P ξ S := fun S => by
    unfold twoEndedGrowthSize
    linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 S 0 0) P)]
  have hAT := hA1 T
  -- `Â(T) ≤ C₁A(T)`, hence `𝖣(T) ≤ C₁A(T)`
  have hDup : deficit η d v P ξ T ≤ C₁ * twoEndedGrowthSize η d v P ξ T := by
    have h := (H1 Ω P ξ hξ d v hw T T hT le_rfl).2
    rw [div_self hT0, Real.one_rpow, mul_one] at h
    have : 1 + deficit η d v P ξ T ≤ hatGrowthSize η d v P ξ T := le_max_right _ _
    linarith
  obtain ⟨-, -, -, -, hDlow, -⟩ := HD Ω P ξ hξ d v hw
  have hDlow' := (hDlow T hT).1
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : C₀ ≤ max (max C₁ C₀) (K ^ 2 * C' ^ 2 + Real.log 4) :=
        (le_max_right _ _).trans (le_max_left _ _)
      nlinarith
    · have : C₁ ≤ max (max C₁ C₀) (K ^ 2 * C' ^ 2 + Real.log 4) :=
        (le_max_left _ _).trans (le_max_left _ _)
      nlinarith
  intro hTT₀ z hz
  have hT3 : 3 ≤ T := (le_max_left _ _).trans hTT₀
  have hT2 : (2 : ℝ) < T := by linarith
  have hTT : 2 * (8 * C₅ / c) ^ δ⁻¹ ≤ T := (le_max_right _ _).trans hTT₀
  -- `A(T) ≥ 8 C₅`
  have hAbig : 8 * C₅ ≤ twoEndedGrowthSize η d v P ξ T := by
    have h := (H1 Ω P ξ hξ d v hw 2 T le_rfl (by linarith)).1
    have hA2 := hA1 2
    have hdiv : twoEndedGrowthSize η d v P ξ T / twoEndedGrowthSize η d v P ξ 2 ≤
        twoEndedGrowthSize η d v P ξ T :=
      div_le_self (by linarith) hA2
    have hpow : 8 * C₅ / c ≤ (T / 2) ^ δ := by
      have h0 : (8 * C₅ / c) ^ δ⁻¹ ≤ T / 2 := by linarith
      have := Real.rpow_le_rpow (by positivity) h0 hδ.le
      rwa [Real.rpow_inv_rpow (by positivity) hδ.ne'] at this
    have : 8 * C₅ ≤ c * (T / 2) ^ δ := by
      rw [div_le_iff₀ hc] at hpow
      linarith
    linarith
  -- the height and its median
  have hY : Measurable (twoEndedHeight η d v ξ 0 T 0 0) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise 0 T
      (by linarith)).2.1 0 0
  have hL2 : MemLp (twoEndedHeight η d v ξ 0 T 0 0) 2 P :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise 0 T
      (by linarith) 0 0 2 (by simp)
  obtain ⟨g, hg, hcdf, hmean⟩ :=
    NewMax.normalScore_and_median_le_mean concavityTails_partMax η hd hv P ξ hξ hT2
  obtain ⟨m, -, hm1, hm2⟩ := NewMax.exists_median_le P hY hg hcdf hmean
  have hcheb := KPZ.sub_two_sd_le_of_median P hL2 hm1
  have hmγ : velocity η d v P ξ * T - C' * twoEndedGrowthSize η d v P ξ T ≤ m := by
    have e1 : meanHeight η d v P ξ T = ∫ ω, twoEndedHeight η d v ξ 0 T 0 0 ω ∂P := rfl
    have e2 : deficit η d v P ξ T = velocity η d v P ξ * T - meanHeight η d v P ξ T := rfl
    have e3 : twoEndedGrowthSize η d v P ξ T =
        1 + Real.sqrt (variance (twoEndedHeight η d v ξ 0 T 0 0) P) := rfl
    rw [hC']
    linarith
  have hint := (H5 η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith) 0 0).2.2.2
  simp only [sub_zero] at hint
  have hkey := high_above_median P _ m _ C₅ θ hm2 hC₅ hAbig hθ0 hθ4 hθC hint
  refine high_values_step P _ hY g hg hcdf m hm1 hm2 _ _ C' θ u₀ z _ (by linarith) hθ0 hθ4 hz
    hC'1 hu₀0 hu₀ hmγ hkey ?_
  exact le_max_right _ _

end KPZ
