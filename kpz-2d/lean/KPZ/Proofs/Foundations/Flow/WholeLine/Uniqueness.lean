module

public import KPZ.Defs.StationaryLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Pullback.Limit
import Mathlib.Topology.Instances.Rat

/-!
# Uniqueness on the whole line

A shared unit interval bounds the initial oscillation discrepancy uniformly.
Additional intervals give summable bounds as the start recedes into the past.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.WholeLine

open Pullback

/-- Every real time is strictly later than some nonpositive integer. -/
public theorem exists_start_lt (t : ℝ) : ∃ n : ℕ, -(n : ℝ) < t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  exact ⟨n, by linarith⟩

private theorem solution_periodic {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    {H : ℝ → Ω → Height} (h : IsStationarySolution η d v ξ P H) (t : ℝ) :
    ∀ᵐ ω ∂P, IsPeriodic l (H t ω) := by
  obtain ⟨n, hn⟩ := exists_start_lt t
  exact (h.solves n).periodic.mono fun _ hw => hw t hn.le

private theorem solution_continuous {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    {H : ℝ → Ω → Height} (h : IsStationarySolution η d v ξ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t => H t ω) := by
  filter_upwards [ae_all_iff.mpr (fun n => (h.solves n).continuousOn)] with ω hw
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨n, hn⟩ := exists_start_lt t
  exact (hw n t hn.le).continuousAt (Ici_mem_nhds hn)

private theorem centers_eq {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {H G : ℝ → Ω → Height}
    (hs : FlowSmoothing.Stmt) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) (hG : IsStationarySolution η d v ξ P G)
    (t : ℝ) :
    ∀ᵐ ω ∂P, center l (H t ω) = center l (G t ω) := by
  let a (n : ℕ) := t - (n : ℝ) - 1
  have hat (n : ℕ) : a n < t := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hae (n : ℕ) : a n + (n : ℝ) + 1 = t := by dsimp [a]; ring
  obtain ⟨M, q, hM, hq, hb⟩ := shared_blocks (η := η) flowBasic hs hd hv hdl hlt hξ
  have hb' (n : ℕ) := hb (a n) n
  simp_rw [hae] at hb'
  choose B hB hE hbound using hb'
  have hsum := finite_bound_sum hM hq (fun n => slab_measurable hξ.toIsWhiteNoise (hB n)) hE
  have hosc (n : ℕ) : ∀ᵐ ω ∂P, ENNReal.ofReal (osc (H t ω - G t ω)) ≤ B n ω := by
    filter_upwards [hbound n, hH.flow _ _ (hat n), hG.flow _ _ (hat n),
      solution_periodic hH (a n), solution_periodic hG (a n)] with ω hb hHf hGf hpH hpG
    rw [hHf, hGf]
    exact hb _ _ hpH hpG
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  filter_upwards [hsum, ae_all_iff.mpr hosc, solution_periodic hH t, solution_periodic hG t]
    with ω hsumω hboundω hpH hpG
  ext x
  have hle (n : ℕ) : ENNReal.ofReal |center l (H t ω) x - center l (G t ω) x| ≤ B n ω :=
    (ENNReal.ofReal_le_ofReal (centered_diff_le hl hlt hpH hpG x)).trans (hboundω n)
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsumω) hle
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp
    (le_antisymm hz bot_le)) (abs_nonneg _)))

private theorem height_offset {l : ℝ≥0∞} {f g : Height} (h : center l f = center l g) :
    f = g + ContinuousMap.const Plane (cellMean l f - cellMean l g) := by
  ext x
  have hx := congrArg (fun k : Height => k x) h
  change f x - cellMean l f = g x - cellMean l g at hx
  change f x = g x + (cellMean l f - cellMean l g)
  linarith only [hx]

public theorem solution_unique {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {H G : ℝ → Ω → Height}
    (hs : FlowSmoothing.Stmt) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) (hG : IsStationarySolution η d v ξ P G) :
    ∀ᵐ ω ∂P, ∀ t, H t ω = G t ω := by
  have htEq (t : ℝ) : ∀ᵐ ω ∂P, H t ω = G t ω := by
    let s := min t 0 - 1
    have hs₀ : s < 0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
    have hst : s < t := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
    have hshift (r : ℝ) (hr : s < r) := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s r hr.le).2.2.1
    filter_upwards [centers_eq hs hd hv hdl hlt hξ hH hG s, solution_periodic hG s,
      hH.flow s 0 hs₀, hG.flow s 0 hs₀, hH.flow s t hst, hG.flow s t hst,
      hH.normalised, hG.normalised, hshift 0 hs₀, hshift t hst]
      with ω hc hp hH₀ hG₀ hHt hGt hmH hmG hf₀ hft
    let c := cellMean l (H s ω) - cellMean l (G s ω)
    have hc' : H s ω = G s ω + ContinuousMap.const Plane c := height_offset hc
    have hzero : H 0 ω = G 0 ω + ContinuousMap.const Plane c := by
      rw [hH₀, hc', (hf₀ _ hp).2.1 c, ← hG₀]
    have hmean := mean_sub hl hlt (H 0 ω) (G 0 ω)
    have hsub : H 0 ω - G 0 ω = ContinuousMap.const Plane c := by
      rw [hzero, add_sub_cancel_left]
    change cellMean l (⇑(H 0 ω - G 0 ω)) = _ at hmean
    rw [hsub, mean_const hl hlt, hmH, hmG, sub_self] at hmean
    rw [hHt, hc', (hft _ hp).2.1 c, ← hGt, hmean]
    simp
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => htEq q),
    solution_continuous hH, solution_continuous hG] with ω hr hCH hCG
  exact congrFun (Rat.denseRange_cast.equalizer hCH hCG (funext hr))
where
  hl : 0 < l := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl

end KPZ.Foundations.WholeLine
