module

public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.Rough.Core
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Sec08.Rough.Moments
import KPZ.Proofs.Sec08.Rough.Ratio

/-!
# Lemma 8.6: rough bounds

Proof of Lemma 8.6: partition `[s+1, t-1]` into
`k ≤ t - s` intervals of length at most one, each the middle half of an interval of twice its
length inside `[s, t]`; `𝔉` is the sum of the `k` successive log ratios, each with a bounded second
moment by Lemma 8.5 (`Removal.partRatio`), which gives the lower bound on the mean;
`E[e^𝔉] = 1` gives the upper bound; the Efron–Stein inequality bounds `Var 𝔉` by `Ck`, so
`A^l(t-s) ≤ C √(t-s)`, and Lemma 8.2 (`ConcavityTails.partHeight`) turns the exponential
moment into all the moments.

The proof is in `KPZ/Proofs/Sec08/Rough/`: `Ratio` (second moment of one log ratio from
`Removal.partRatio`), `Grid` (the partition), `Null` (masses of null active sets), `Height`
(`E 𝔉 ≤ 0`), `Mean` (successive removals), `Projection`, `Region` and `Variance` (Efron–Stein),
`Core` (mean, variance and `A`), `Moments` (moments from the exponential moment).

Used from the Foundations: `EfronStein`, `NoiseIndependence`, `NoiseGeneration`, `Locality`,
`MassMeanOne`, `Measurability`, `TwoEndedConvex`, `TwoEndedIntegrable`, `TwoEndedInvariance`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 8.6**, from Lemma 8.5 (the ratio) and Lemma 8.2 (the height). -/
theorem roughBounds_of (h1 : KPZ.Removal.partRatio.Stmt) (h2 : KPZ.ConcavityTails.partHeight.Stmt) :
    KPZ.RoughBounds.Stmt := by
  intro η C₀ hC₀
  obtain ⟨C₁, hC₁, hlog⟩ := Rough.log_ratio_sq h1 η C₀ hC₀
  obtain ⟨C₂, c₂, hC₂, hc₂, hh2⟩ := h2
  refine ⟨1 + C₁, fun p => (1 + Real.sqrt (2 * C₁)) * max p 1 / c₂ * C₂ ^ (1 / max p 1),
    by positivity, fun p => by positivity, ?_⟩
  intro d v hw l hl8 hdl Ω _ P _ ξ hξ s t hst x y
  have hst' : s < t := by linarith
  have core := Rough.rough_core hw.d_pos hw.v_pos.le hdl hξ hst x y hC₁ fun I a b hI hIb has hab
    hbt hba => hlog d v hw l hl8 hdl Ω P ξ hξ I s t hst' hI hIb x y a b has hab hbt hba
  obtain ⟨hlow, hup, hA⟩ := core
  refine ⟨by linarith, hup, fun p hp => ?_⟩
  obtain ⟨-, hexp, -⟩ := hh2 η d v l hw.d_pos hw.v_pos hdl Ω P ξ hξ s t hst x y
  set F := twoEndedHeight η d v ξ s t x y with hF
  have hApos : 0 < twoEndedGrowthSize η d v P ξ (t - s) := by
    unfold twoEndedGrowthSize; positivity
  have hX : Measurable fun ω => F ω - ∫ ω', F ω' ∂P :=
    (Rough.measurable_height hw.d_pos hw.v_pos.le hdl hξ.toIsWhiteNoise hst x y).sub
      measurable_const
  have hmom := Rough.eLpNorm_le_of_exp_moment hX hApos hc₂ hC₂ hexp hp
  refine hmom.trans (ENNReal.ofReal_le_ofReal ?_)
  beta_reduce
  rw [max_eq_left hp]
  have hs : 0 ≤ Real.sqrt (t - s) := Real.sqrt_nonneg _
  calc twoEndedGrowthSize η d v P ξ (t - s) * p / c₂ * C₂ ^ (1 / p)
      ≤ (1 + Real.sqrt (2 * C₁)) * Real.sqrt (t - s) * p / c₂ * C₂ ^ (1 / p) := by gcongr
    _ = (1 + Real.sqrt (2 * C₁)) * p / c₂ * C₂ ^ (1 / p) * Real.sqrt (t - s) := by ring

end KPZ
