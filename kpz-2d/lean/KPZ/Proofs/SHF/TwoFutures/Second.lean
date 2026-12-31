module

public import KPZ.Proofs.SHF.TwoFutures.Sync
public import KPZ.Proofs.SHF.TwoFutures.Tools
import KPZ.Proofs.Foundations.Maps.Resample
import KPZ.Proofs.Closed.FoundationsStationarySolution

/-!
# Corollary 4.2: the second future as a stationary sequence

`paper-shf/sections/04-stationary.tex:194`: "The past `(H_t)_{t ≤ 0}` continued by `H²`, with the
noise before the time `0` continued by `W²`, has the law of `H` with its noise. So Lemma 4.3,
Corollary 5.6(ii) and Lemma 4.5 apply to each of the two futures."

`secondSeq S hdl`: the stationary sequence with the data of `S` (`ε_k, v_k, L_k`, the same sample
spaces), the pasted noises `ξ₂ = ξ` before `0`, `ξ'` after (`pastedNoise`, a regular white noise by
`Maps.isRegularWhiteNoise_resample`), and stationary solutions `G` driven by them
(`Foundations.stationarySolution`). By `Sync.lean`:
* `second_measure_zero`: `ν^{(k),2}_0 = ν^{(k)}_0` almost surely;
* `second_measure`: its measures are those of the second future `H2` almost surely;
* `second_kernels`: its kernels at nonnegative times are those of `ξ'`, on one null set;
* `second_obs`: hence the observables of Theorem A(iii) agree almost surely.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TwoFuturesProof

variable {η : Mollifier} {R : ℝ}

/-- The sample spaces of a two-future sequence carry probability measures. -/
public instance twoFuture_prob (S : TwoFutureSequence η R) (k : ℕ) :
    IsProbabilityMeasure (S.P k) :=
  S.prob k

/-- The pasted noise of a two-future sequence is a regular white noise. -/
public theorem pasted_white (S : TwoFutureSequence η R) (k : ℕ) :
    IsRegularWhiteNoise (ENNReal.ofReal (S.side k)) (pastedNoise (S.ξ k) (S.ξ' k)) (S.P k) :=
  Maps.isRegularWhiteNoise_resample (S.white k) (S.white' k) (S.indep' k).symm measurableSet_past

/-- A stationary solution driven by the pasted noise. -/
public theorem exists_second (S : TwoFutureSequence η R) (hdl : ∀ k, S.eps k ≤ S.side k)
    (k : ℕ) :
    ∃ G, IsStationarySolution η (S.eps k) (S.v k) (pastedNoise (S.ξ k) (S.ξ' k)) (S.P k) G :=
  (Foundations.stationarySolution η (S.eps k) (S.v k) _ (S.eps_pos k) (S.v_pos k).le
    (ENNReal.ofReal_le_ofReal (hdl k)) ENNReal.ofReal_lt_top (S.Ω k) (S.P k) _
    (pasted_white S k)).1

/-- **The second future as a stationary sequence**: the data of `S` with the pasted noises and
stationary solutions driven by them. -/
@[expose] public noncomputable def secondSeq (S : TwoFutureSequence η R)
    (hdl : ∀ k, S.eps k ≤ S.side k) : StationarySequence η R where
  eps := S.eps
  v := S.v
  side := S.side
  eps_pos := S.eps_pos
  v_pos := S.v_pos
  tendsto_eps := S.tendsto_eps
  tendsto_side := S.tendsto_side
  length_eq := S.length_eq
  Ω := S.Ω
  m := S.m
  P := S.P
  prob := S.prob
  ξ k := pastedNoise (S.ξ k) (S.ξ' k)
  white k := pasted_white S k
  H k := (exists_second S hdl k).choose
  stationary k := (exists_second S hdl k).choose_spec

variable (S : TwoFutureSequence η R) (hdl : ∀ k, S.eps k ≤ S.side k) (k : ℕ)

/-- The second future starts from `H_0`. -/
public theorem second_start : ∀ᵐ ω ∂S.P k, (secondSeq S hdl).H k 0 ω = S.H k 0 ω :=
  start_eq (P := S.P k) (S.eps_pos k) (S.v_pos k).le (ENNReal.ofReal_le_ofReal (hdl k))
    ENNReal.ofReal_lt_top (S.white k) (S.white' k).toIsWhiteNoise (S.stationary k)
    ((secondSeq S hdl).stationary k)

/-- The heights of the second sequence are those of the second future, almost surely. -/
public theorem second_height (t : ℝ≥0) :
    ∀ᵐ ω ∂S.P k, (secondSeq S hdl).H k t ω = S.H2 k t ω := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · filter_upwards [second_start S hdl k] with ω h
    rw [NNReal.coe_zero, h]
    simp [TwoFutureSequence.H2]
  · have ht' : (0 : ℝ) < t := ht
    filter_upwards [future_eq (S.eps_pos k) (S.v_pos k).le (ENNReal.ofReal_le_ofReal (hdl k))
      ENNReal.ofReal_lt_top (S.white k) (S.white' k).toIsWhiteNoise (S.stationary k)
      ((secondSeq S hdl).stationary k) ht'] with ω h
    rw [h]
    simp [TwoFutureSequence.H2, not_le.2 ht']

/-- The measures of the second sequence are those of the second future, almost surely. -/
public theorem second_measure (t : ℝ≥0) :
    (secondSeq S hdl).measure k t =ᵐ[S.P k] heightMeasure (S.H2 k) R t := by
  filter_upwards [second_height S hdl k t, second_height S hdl k 0] with ω h1 h2
  have h1' : (secondSeq S hdl).H k t ω = S.H2 k t ω := h1
  have h2' : (secondSeq S hdl).H k 0 ω = S.H2 k 0 ω := h2
  simp only [StationarySequence.measure, heightMeasure, h1', h2']

/-- At the time `0`, the measures of the two futures agree almost surely. -/
public theorem second_measure_zero :
    (secondSeq S hdl).measure k 0 =ᵐ[S.P k] S.measure k 0 := by
  filter_upwards [second_start S hdl k] with ω h
  have h' : (secondSeq S hdl).H k 0 ω = S.H k 0 ω := h
  simp only [StationarySequence.measure, heightMeasure, h']

/-- The kernels of the second sequence at nonnegative times are those of `ξ'`. -/
public theorem second_kernels : ∀ᵐ ω ∂S.P k, ∀ s t : ℝ, 0 ≤ s →
    (secondSeq S hdl).kernels k s t ω = kernelFlow η (S.eps k) (S.v k) (S.ξ' k) s t ω := by
  filter_upwards [ae_noise_zero (S.white k).toIsWhiteNoise] with ω hω s t hs
  exact kernelFlow_pasted_future η _ _ (S.ξ k) (S.ξ' k) hω hs

/-- The observables of Theorem A(iii) of the second sequence are those of the second future. -/
public theorem second_obs (j : StationaryObs) :
    stationaryObs (fun t => (secondSeq S hdl).measure k t) ((secondSeq S hdl).kernels k) j
      =ᵐ[S.P k] stationaryObs (fun t => heightMeasure (S.H2 k) R t)
        (kernelFlow η (S.eps k) (S.v k) (S.ξ' k)) j :=
  stationaryObs_ae_congr (second_measure S hdl k) (second_kernels S hdl k) j

end KPZ.SHF.TwoFuturesProof
