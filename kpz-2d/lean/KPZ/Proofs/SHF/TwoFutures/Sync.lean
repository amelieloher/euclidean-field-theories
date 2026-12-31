module

public import KPZ.Proofs.SHF.TwoFutures.Locality
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Foundations.Flow.Pullback.Limit

/-!
# Corollary 4.2: the second future is a stationary solution that agrees with `H` up to time `0`

`paper-shf/sections/04-stationary.tex:194`: "The past `(H_t)_{t ≤ 0}` continued by `H²`, with the
noise before the time `0` continued by `W²`, has the law of `H` with its noise."

Let `G` be a stationary solution driven by the pasted noise `ξ₂` (`ξ` before `0`, `ξ'` after).
Then `G_0 = H_0` almost surely (`start_eq`): the argument of uniqueness of the stationary solution
(`Foundations.WholeLine.solution_unique`, its `centers_eq`) only uses the flow up to the time `0`,
where the flows of `ξ` and `ξ₂` agree (`flow_pasted_past`). Hence, for `t > 0`,
`G_t = flow^{ξ'}_{0,t}(H_0)` almost surely (`future_eq`): `G` is the second future.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.SHF.TwoFuturesProof

open KPZ.Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ ξ' : NoiseSpace l → Ω → ℝ} {H G : ℝ → Ω → Height}

/-- The heights of a stationary solution are periodic at every time, almost surely (copied from
`TheoremAProof.ae_isPeriodic`). -/
theorem ae_periodic {ζ : NoiseSpace l → Ω → ℝ} (hH : IsStationarySolution η d v ζ P H) (t : ℝ) :
    ∀ᵐ ω ∂P, IsPeriodic l (H t ω) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-t)
  filter_upwards [(hH.solves n).periodic] with ω hω
  exact hω t (by linarith)

/-- Two heights with the same centring differ by a constant (copied from
`Foundations.WholeLine`, private there). -/
theorem height_offset' {f g : Height} (h : center l f = center l g) :
    f = g + ContinuousMap.const Plane (cellMean l f - cellMean l g) := by
  ext x
  have hx := congrArg (fun k : Height => k x) h
  change f x - cellMean l f = g x - cellMean l g at hx
  change f x = g x + (cellMean l f - cellMean l g)
  linarith only [hx]

variable [IsProbabilityMeasure P]

/-- The centrings of `H` and `G` agree at every time `t ≤ 0` (the argument of
`Foundations.WholeLine.centers_eq`, with the flow of the pasted noise read as that of `ξ`). -/
theorem centers_eq_past (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsWhiteNoise l ξ' P)
    (hH : IsStationarySolution η d v ξ P H)
    (hG : IsStationarySolution η d v (pastedNoise ξ ξ') P G) {t : ℝ} (ht : t ≤ 0) :
    ∀ᵐ ω ∂P, center l (H t ω) = center l (G t ω) := by
  have hl : 0 < l := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  let a (n : ℕ) := t - (n : ℝ) - 1
  have hat (n : ℕ) : a n < t := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hae (n : ℕ) : a n + (n : ℝ) + 1 = t := by dsimp [a]; ring
  obtain ⟨M, q, hM, hq, hb⟩ := Pullback.shared_blocks (η := η) flowBasic flowSmoothing hd hv hdl
    hlt hξ
  have hb' (n : ℕ) := hb (a n) n
  simp_rw [hae] at hb'
  choose B hB hE hbound using hb'
  have hsum := Pullback.finite_bound_sum hM hq
    (fun n => Pullback.slab_measurable hξ.toIsWhiteNoise (hB n)) hE
  have hosc (n : ℕ) : ∀ᵐ ω ∂P, ENNReal.ofReal (osc (H t ω - G t ω)) ≤ B n ω := by
    filter_upwards [hbound n, hH.flow _ _ (hat n), hG.flow _ _ (hat n),
      ae_periodic hH (a n), ae_periodic hG (a n), ae_noise_zero hξ'] with ω hb hHf hGf hpH hpG hz
    rw [hHf, hGf, flow_pasted_past η d v ξ ξ' hz ht]
    exact hb _ _ hpH hpG
  filter_upwards [hsum, ae_all_iff.mpr hosc, ae_periodic hH t, ae_periodic hG t]
    with ω hsumω hboundω hpH hpG
  ext x
  have hle (n : ℕ) : ENNReal.ofReal |center l (H t ω) x - center l (G t ω) x| ≤ B n ω :=
    (ENNReal.ofReal_le_ofReal (Pullback.centered_diff_le hl hlt hpH hpG x)).trans (hboundω n)
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsumω) hle
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp
    (le_antisymm hz bot_le)) (abs_nonneg _)))

/-- **Synchronisation**: a stationary solution driven by the pasted noise starts from `H_0`. -/
public theorem start_eq (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsWhiteNoise l ξ' P)
    (hH : IsStationarySolution η d v ξ P H)
    (hG : IsStationarySolution η d v (pastedNoise ξ ξ') P G) :
    ∀ᵐ ω ∂P, G 0 ω = H 0 ω := by
  have hl : 0 < l := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  have h10 : (-1 : ℝ) < 0 := by norm_num
  filter_upwards [centers_eq_past hd hv hdl hlt hξ hξ' hH hG h10.le, ae_periodic hG (-1),
    hH.flow (-1) 0 h10, hG.flow (-1) 0 h10, hH.normalised, hG.normalised,
    (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ (-1) 0 h10.le).2.2.1, ae_noise_zero hξ']
    with ω hc hp hH₀ hG₀ hmH hmG hf₀ hz
  let c := cellMean l (H (-1) ω) - cellMean l (G (-1) ω)
  have hc' : H (-1) ω = G (-1) ω + ContinuousMap.const Plane c := height_offset' hc
  have hzero : H 0 ω = G 0 ω + ContinuousMap.const Plane c := by
    rw [hH₀, hc', (hf₀ _ hp).2.1 c, hG₀, flow_pasted_past η d v ξ ξ' hz le_rfl]
  have hmean := Pullback.mean_sub hl hlt (H 0 ω) (G 0 ω)
  have hsub : H 0 ω - G 0 ω = ContinuousMap.const Plane c := by
    rw [hzero, add_sub_cancel_left]
  change cellMean l (⇑(H 0 ω - G 0 ω)) = _ at hmean
  rw [hsub, Pullback.mean_const hl hlt, hmH, hmG, sub_self] at hmean
  rw [hzero, hmean]
  ext x
  simp

/-- **The second future**: for `t > 0`, `G_t = flow^{ξ'}_{0,t}(H_0)` almost surely. -/
public theorem future_eq (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsWhiteNoise l ξ' P)
    (hH : IsStationarySolution η d v ξ P H)
    (hG : IsStationarySolution η d v (pastedNoise ξ ξ') P G) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂P, G t ω = flow η d v ξ' 0 t (H 0 ω) ω := by
  filter_upwards [hG.flow 0 t ht, start_eq hd hv hdl hlt hξ hξ' hH hG,
    ae_noise_zero hξ.toIsWhiteNoise] with ω h1 h2 h3
  rw [h1, h2, flow_pasted_future η d v ξ ξ' h3 le_rfl]

end KPZ.SHF.TwoFuturesProof
