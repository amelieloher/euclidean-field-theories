module

public import KPZ.Statements.Sec09a.Levels
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec09a.Forecast
public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec09a.Signal
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.LongFlat.ObservationChoice
import KPZ.Proofs.Sec09a.LongFlat.GrowthUpper
import KPZ.Proofs.Sec09a.LongFlat.SelectLevel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Lemma 9.13: long flat ranges

The observation-time construction and selection from the candidate levels.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace KPZ

open LongFlat

private theorem level_mono {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {Cw ε ε' d v b ℓ : ℝ}
    {P : Measure Ω} {ξ : NoiseSpace ⊤ → Ω → ℝ} {N s a : ℕ}
    (hεε' : ε ≤ ε') (hε' : ε' ≤ 1) (h : IsLevel η Cw ε P ξ d v N s a b ℓ) :
    IsLevel η Cw ε' P ξ d v N s a b ℓ := by
  obtain ⟨⟨he, _, hw, hN, hs, ha, hb, hL, hg, hg', hg'', hsa, hlog, hbudget, hshort, hcap, hcost⟩, hI⟩ := h
  have hL₀ : 0 ≤ ℓ := (one_div_pos.mpr he).le.trans hL
  have hNb : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hb₀ : 0 ≤ b := by linarith
  refine ⟨⟨he.trans_le hεε', hε', hw, hN, hs, ha, hb,
    (one_div_le_one_div_of_le he hεε').trans hL, hg, hg', hg'', hsa, hlog,
    hbudget.trans (mul_le_mul_of_nonneg_right hεε' hb₀),
    hshort.trans (mul_le_mul_of_nonneg_right (min_le_min hεε' le_rfl) hNb),
    hcap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hεε' hb₀) hNb),
    hcost.trans (mul_le_mul_of_nonneg_right hεε' hNb)⟩,
    hI.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεε' hL₀))⟩

/-- Long flat ranges under the hypotheses available at Lemma 9.13. -/
theorem longFlatRanges_of (h1 : LocalTest.Stmt) (h2 : Concentration.Stmt)
    (h3 : Forecast.partI.Stmt) (h4 : Forecast.partII.Stmt) (h5 : Deficit.Stmt)
    (h6 : HighValueAtNewMax.Stmt) (h7 : SampledInterval.partII.Stmt)
    (h8 : LevelDisplacement.Stmt) (h10 : RoughBounds.Stmt) (h14 : SampledPathTails.Stmt) :
    LongFlatRanges.Stmt := by
  intro η Cw hCw habs ε' hε' hε'₁
  obtain ⟨ε₀, C, hε₀, hC, hneigh⟩ := levelNeighbourInformation h7 h8 η Cw hCw
  obtain ⟨K, hK, hupper⟩ := polynomialHatGrowthSize h10 h5 η Cw hCw
  let ε := min ε' ε₀
  have hε : 0 < ε := lt_min hε' hε₀
  have hε₁ : ε ≤ 1 := (min_le_left _ _).trans hε'₁
  let H := max 256 (K * 64 ^ (3 / 5 : ℝ) + 1)
  have hH : 256 ≤ H := le_max_left _ _
  have hH' : K * 64 ^ (3 / 5 : ℝ) < H := (lt_add_one _).trans_le (le_max_right _ _)
  let d₀ := min (1 / 200 : ℝ) (ε / (100 * (C + 85)))
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hchoice (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ d₀) :
      ∃ Tmin : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ T r i₀ : ℕ, Tmin ≤ T →
        ∀ h : ℝ, ObservationBounds η d v P ξ δ (ε / 2) H T r i₀ h →
      ∃ (s a : ℕ) (b ℓ : ℝ), IsLevel η Cw ε' P ξ d v (r * T) s a b ℓ := by
    have hδ' : δ < 1 / 100 := (hd.trans (min_le_left _ _)).trans_lt (by norm_num)
    have hδ₁ : δ ≤ 1 := by linarith
    have hsmall' : δ * (100 * (C + 85)) ≤ ε := by
      exact (le_div_iff₀ (by positivity)).1 (hd.trans (min_le_right _ _))
    have hδε : δ ≤ ε / 25 := by nlinarith only [hsmall', hδ, mul_nonneg hδ.le hC.le]
    have hsmall : (C + 84) * δ < 0.1 * ε := by
      nlinarith only [hsmall', hδ, hε]
    obtain ⟨T₁, hT₁, hcandidates⟩ := retainedCandidateFamily η Cw ε δ hε hε₁ hδ (by linarith) hδε
    obtain ⟨T₂, _, hInfo⟩ := observationFinestInformation h14 h3 h4 η Cw δ hCw hδ hδ'
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.1
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.99)).eventually_ge_atTop (64 : ℝ))
    let Tmin := max (max T₁ T₂) ⌈T₃⌉₊
    refine ⟨Tmin, ?_⟩
    intro Ω _ P _ ξ hξ d v hw T r i₀ hT h obs
    have hT₁' : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
    have hT₂' : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
    have hT₃' : T₃ ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
    have hT₆₄ : 64 ≤ T := hT₁.trans hT₁'
    have hupper' (j : ℕ) (hj : 4 ≤ j) :
        hatGrowthSize η d v P ξ j ≤ K * (j : ℝ) ^ (3 / 5 : ℝ) :=
      hupper Ω P ξ hξ d v hw j (by exact_mod_cast (show 2 ≤ j by omega))
    have ht := initialPassage_ge hK obs.start_pos (hT₃ _ hT₃')
      (hH'.trans_le ((le_max_right _ _).trans obs.height_ge)) hupper'
    obtain ⟨n, hn, hlen, hbase⟩ := hcandidates Ω P ξ d v hw T r i₀ hT₁' h H obs ht
    obtain ⟨s, a, b, ℓ, hlevel⟩ := selectLevel hξ hw hT₆₄ hH hε hδ hδ₁ hC hsmall obs ht hn hlen hbase
      (hInfo Ω P ξ hξ d v hw T r i₀ hT₂' h (ε / 2) H obs)
      (hneigh Ω P ξ hξ ε (min_le_right _ _) d v (r * T))
    exact ⟨s, a, b, ℓ, level_mono (min_le_left _ _) hε'₁ hlevel⟩
  have hhalf : 0 < ε / 2 := half_pos hε
  by_cases hpower : ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, UniformLowerPower η Cw ζ N
  · obtain ⟨ζ, hζ, N₀, hlower⟩ := hpower
    let δ := min d₀ (ζ / 2)
    have hδ : 0 < δ := lt_min hd₀ (half_pos hζ)
    have hδ₀ : δ ≤ d₀ := min_le_left _ _
    have hδ' : δ < 1 / 100 := (hδ₀.trans (min_le_left _ _)).trans_lt (by norm_num)
    have hδζ : δ < ζ := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨Tmin, hfinish⟩ := hchoice δ hδ hδ₀
    obtain ⟨T₁, hT₁, hObs⟩ := observationOfRatioMax h2 h6 η Cw δ (ε / 2) H hCw hδ hδ' hhalf
    let T := max Tmin T₁
    have hT : 4 ≤ T := hT₁.trans (le_max_right _ _)
    have hTr : (1 : ℝ) < T := by exact_mod_cast (show 1 < T by omega)
    have hα : 0 < 1 / (T : ℝ) := one_div_pos.mpr (by linarith)
    have hα' : 1 / (T : ℝ) < 1 := (div_lt_one (by linarith)).2 hTr
    obtain ⟨x, hx⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.mpr hδζ)).eventually_gt_atTop
      (K * (T : ℝ) ^ (3 / 5 : ℝ)))
    let m := max (max 4 N₀) ⌈x⌉₊
    obtain ⟨Ω, mΩ, P, hP, ξ, hξ, d, v, hw, t, ht, hearly⟩ :=
      habs δ hδ hδ' (1 / T) hα hα' m
    have hm : m ≤ ⌊t⌋₊ := Nat.le_floor ht
    have ht₄ : 4 ≤ ⌊t⌋₊ := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
    have hlow := hlower Ω P ξ hξ d v hw ⌊t⌋₊
      (((le_max_right _ _).trans (le_max_left _ _)).trans hm)
    have hlarge := hx (⌊t⌋₊ : ℕ) ((Nat.le_ceil x).trans (by
      exact_mod_cast (le_max_right _ _).trans hm))
    have hup (j : ℕ) (hj : 4 ≤ j) :
        hatGrowthSize η d v P ξ j ≤ K * (j : ℝ) ^ (3 / 5 : ℝ) :=
      hupper Ω P ξ hξ d v hw j (by exact_mod_cast (show 2 ≤ j by omega))
    obtain ⟨r, hr, hmax⟩ := observationRatioMax hT ht₄ hδ hK hlarge hlow hup hearly
    obtain ⟨i₀, hobs⟩ := hObs Ω P ξ hξ d v hw T r (le_max_right _ _) hr hmax
    obtain ⟨s, a, b, ℓ, hlevel⟩ := hfinish Ω P ξ hξ d v hw T r i₀ (le_max_left _ _) _ hobs
    exact ⟨Ω, mΩ, P, hP, ξ, hξ, d, v, r * T, s, a, b, ℓ, hlevel⟩
  · obtain ⟨Tmin, hfinish⟩ := hchoice d₀ hd₀ le_rfl
    obtain ⟨Ω, mΩ, P, hP, ξ, hξ, d, v, T, hw, hT, _, hobs⟩ :=
      observationOfSubpower h1 h2 h3 h5 h10 h14 η Cw d₀ (ε / 2) H hCw hhalf Tmin hpower hd₀
    obtain ⟨s, a, b, ℓ, hlevel⟩ := hfinish Ω P ξ hξ d v hw T 1 0 hT _ hobs
    exact ⟨Ω, mΩ, P, hP, ξ, hξ, d, v, 1 * T, s, a, b, ℓ, hlevel⟩

end KPZ
