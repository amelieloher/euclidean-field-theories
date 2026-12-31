module

public import Phi44Eps.Proofs.S18A.HeatBathCost.Mobility
import Phi44Eps.Proofs.S18A.HeatBathCost.Spectral
import Phi44Eps.Proofs.S18A.HeatBath.CriticalLimit
import Phi44Eps.Proofs.S18A.HeatBath.Schur
import Phi44Eps.Proofs.S15.Packet.Variance
import Phi44Eps.Proofs.S15.Packet.Limit
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.Foundations.PacketWave.Targets
import Phi44Eps.Proofs.S18A.ToSpins.Packet
import Mathlib.Topology.Order.IntermediateValue

/-! The half-time bounds in the proof of Theorem A.1, paper lines 9463 and 9469–9471. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Matrix

namespace Phi44Eps.Proofs.HeatCost

private theorem sum_abs_periodize_le (n : ℕ) [NeZero n] {v : Field} (hv : Summable fun x => |v x|) :
    ∑ z, |periodize n v z| ≤ ∑' x, |v x| := by
  let s : TorusField n := fun z => SignType.sign (periodize n v z)
  have hs (z : TorusSite n) : |s z| ≤ 1 := by
    rcases lt_trichotomy (periodize n v z) 0 with h | h | h <;> simp [s, h]
  have h1 := LocalLimits.fieldPairing_periodize n hv s
  have h2 : ∑ z, |periodize n v z| = fieldPairing v fun x => s (torusProj n x) := by
    rw [← h1, fieldPairing, tsum_fintype]
    exact Finset.sum_congr rfl fun z _ => (self_mul_sign _).symm
  rw [h2, fieldPairing]
  refine (Real.le_norm_self _).trans (tsum_of_norm_bounded hv.hasSum fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hs _)

private theorem exists_rate_of_length {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ioi 0))
    (hlim : Tendsto f (𝓝[>] 0) atTop) {l : ℝ} (hl : f 1 ≤ l) :
    ∃ κ : ℝ, 0 < κ ∧ f κ = l := by
  have he := hlim.eventually (eventually_ge_atTop l)
  have hsmall : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨k, hkL, hk1, hk0⟩ := (he.and (hsmall.and self_mem_nhdsWithin)).exists
  have hk : 0 < k := hk0
  obtain ⟨κ, hκ, hκeq⟩ := intermediate_value_Icc' hk1.le
    (hc.mono fun _ hx => hk.trans_le hx.1) ⟨hl, hkL⟩
  exact ⟨κ, hk.trans_le hκ.1, hκeq⟩

private theorem critical_schur {ε C s₀ A B : ℝ} (H : Inputs C ε ⊤ s₀ A B)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) {v : Field} (hv : Summable fun x => |v x|)
    (hnorm : Tendsto (fun n : ℕ+ => sqNorm (periodize n v)) atTop (𝓝 1))
    (κ : ℝ) (hκ : 0 < κ) : criticalHeatBathPacket ε v κ ≤ criticalHeatBathZero ε κ := by
  have hres := ((heatBathResponseCriticalLimit ε hε).2 v hv).1 κ hκ
  have hz := (heatBathResponseCriticalLimit ε hε).1.1 κ hκ
  have hsnd : Tendsto Prod.snd (criticalLimit ε ⊤) atTop := tendsto_snd.mono_left curry_le_prod
  have hprod := hz.mul (hnorm.comp hsnd)
  rw [mul_one] at hprod
  apply le_of_tendsto_of_tendsto hres hprod
  filter_upwards [H.estimates (4 * s₀) le_rfl] with q HQ
  exact (heatBathResponseSchur ε hε q.1 q.2 (neg_pos.1 (HQ.admissible.param.2 rfl)) κ _ hκ).2

private theorem lower_packet_at {ε C A B s₀ c d L τ : ℝ} (H : Inputs C ε ⊤ s₀ A B)
    (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hd1 : d ≤ 1) (hdc : d ≤ c / 4)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5))
    (hpos : ∀ κ : ℝ, 0 < κ → 0 < criticalHeatBathZero ε κ)
    (hcont : ContinuousOn (responseLength ε (criticalHeatBathZero ε)) (Set.Ioi 0))
    (hlim : Tendsto (responseLength ε (criticalHeatBathZero ε)) (𝓝[>] 0) atTop)
    (hL : 1 ≤ L) (hl : responseLength ε (criticalHeatBathZero ε) 1 ≤ d * L)
    (hbig : 2 * C * max (4 * s₀) (C * s₀) ≤ d * L)
    {v : Field} (hSchur : ∀ κ : ℝ, 0 < κ → criticalHeatBathPacket ε v κ ≤ criticalHeatBathZero ε κ)
    (hanti : StrictAntiOn (criticalHeatBathPacket ε v) (Set.Ioi 0))
    {V : ℝ} (hV : c * L ^ alphaExp ε ≤ V)
    (hτ : 0 < τ) (hhalf : criticalHeatBathPacket ε v (1 / τ) = 1 / 2 * V) :
    L ^ alphaExp ε * (criticalCost ε ⊤ s₀ L).toReal ≤ (4 * C ^ 6 / d ^ 3) * τ := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hpow : 0 < L ^ alphaExp ε := Real.rpow_pos_of_pos hL0 _
  obtain ⟨κ, hκ, hlκ⟩ := exists_rate_of_length hcont hlim hl
  have ha : 0 < responseInvMobility (criticalHeatBathZero ε) κ := inv_pos.2 (mul_pos hκ (hpos κ hκ))
  have heqL : responseLength ε (criticalHeatBathZero ε) κ ^ alphaExp ε = criticalHeatBathZero ε κ := length_power hε (hpos κ hκ)
  have hresp := hSchur κ hκ
  rw [← heqL, hlκ] at hresp
  have hdα : d ^ alphaExp ε ≤ d := by
    nth_rw 2 [← Real.rpow_one d]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (alpha_range hε).1
  have hpow' : (d * L) ^ alphaExp ε ≤ c / 4 * L ^ alphaExp ε := by
    rw [Real.mul_rpow hd.le hL0.le]
    exact mul_le_mul_of_nonneg_right (hdα.trans hdc) hpow.le
  have hsmall : criticalHeatBathPacket ε v κ < V / 2 := by
    have := mul_pos hc hpow
    linarith only [hresp, hpow', hV, this]
  have hrate : 1 / τ ≤ κ := by
    by_contra hn
    have h := hanti.antitoneOn hκ (one_div_pos.mpr hτ) (le_of_not_ge hn)
    linarith only [hhalf, hsmall, h]
  have htime : 1 / κ ≤ τ :=
    (div_le_iff₀ hκ).2 (by have := (div_le_iff₀ hτ).1 hrate; linarith only [this])
  have heq : 1 / κ = responseInvMobility (criticalHeatBathZero ε) κ * (d * L) ^ alphaExp ε := by
    rw [responseInvMobility, ← heqL, hlκ]
    have hp := Real.rpow_pos_of_pos (mul_pos hd hL0) (alphaExp ε)
    field_simp [hκ.ne', hp.ne']
  rw [heq, Real.mul_rpow hd.le hL0.le] at htime
  have hdα' : d ^ 2 ≤ d ^ alphaExp ε := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (alpha_range hε).2.le
  have htime' : responseInvMobility (criticalHeatBathZero ε) κ * (d ^ 2 * L ^ alphaExp ε) ≤ τ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdα' hpow.le) ha.le).trans htime
  have hs := H.start
  have hR : 4 * s₀ ≤ d * L := by
    have := le_max_left (4 * s₀) (C * s₀)
    have hh := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * C)
    have hh' := mul_le_mul_of_nonneg_right H.const_ge (show 0 ≤ 4 * s₀ by linarith)
    nlinarith only [hbig, hh, hh', hs]
  have hRL : d * L ≤ L := mul_le_of_le_one_left hL0.le hd1
  have hlow := lower_mobility_at H hC hε hκ (hpos κ hκ) (by rwa [hlκ])
  rw [hlκ] at hlow
  have hG := cost_real_growth H hC hR hRL
  have hratio : L / (d * L) = 1 / d := by field_simp [hL0.ne', hd.ne']
  rw [hratio] at hG
  have hcost : (criticalCost ε ⊤ s₀ L).toReal ≤ (4 * C ^ 6 / d) * responseInvMobility (criticalHeatBathZero ε) κ := by
    refine hG.trans ((mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ C * (1 / d))).trans_eq ?_)
    ring
  calc
    _ ≤ L ^ alphaExp ε * (4 * C ^ 6 / d * responseInvMobility (criticalHeatBathZero ε) κ) :=
      mul_le_mul_of_nonneg_left hcost hpow.le
    _ = (4 * C ^ 6 / d ^ 3) * (responseInvMobility (criticalHeatBathZero ε) κ * (d ^ 2 * L ^ alphaExp ε)) := by
      field_simp [hd.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left htime' (by positivity)

private theorem far_error {ε B c D d L : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hB : 0 < B) (hc : 0 < c) (hD : 0 < D)
    (hd : 1 ≤ d) (hd' : 16 * B * D ^ 2 / c ≤ d) (hL : 0 < L)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ D * L ^ (3 / 2 : ℝ)) :
    B * (d * L) ^ (-(3 - alphaExp ε)) * s ^ 2 ≤ c / 16 * L ^ alphaExp ε := by
  have hd0 : 0 < d := one_pos.trans_le hd
  have hdp : d ≤ d ^ (3 - alphaExp ε) := by
    nth_rw 1 [← Real.rpow_one d]
    exact Real.rpow_le_rpow_of_exponent_le hd (by linarith [(alpha_range hε).2])
  have hdn : d ^ (-(3 - alphaExp ε)) ≤ d⁻¹ := by
    rw [Real.rpow_neg hd0.le]
    exact inv_anti₀ hd0 hdp
  have hcoef : B * D ^ 2 * d ^ (-(3 - alphaExp ε)) ≤ c / 16 := by
    refine (mul_le_mul_of_nonneg_left hdn (by positivity : 0 ≤ B * D ^ 2)).trans ?_
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hd0).2
    have hh := (div_le_iff₀ hc).1 hd'
    linarith only [hh]
  have hpow : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ (3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hL.le]
    norm_num
  have hpow' : L ^ (-(3 - alphaExp ε)) * L ^ (3 : ℝ) = L ^ alphaExp ε := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  calc
    _ ≤ B * (d * L) ^ (-(3 - alphaExp ε)) * (D * L ^ (3 / 2 : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs' 2) (by positivity)
    _ = B * D ^ 2 * d ^ (-(3 - alphaExp ε)) * (L ^ (-(3 - alphaExp ε)) * L ^ (3 : ℝ)) := by
      rw [Real.mul_rpow hd0.le hL.le, mul_pow, hpow]
      ring
    _ ≤ _ := by rw [hpow']; exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL.le _)

private theorem packet_response_large {ε C A B s₀ c D d E L : ℝ} (H : Inputs C ε ⊤ s₀ A B)
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hD : 0 < D) (hE : 0 < E)
    (hd : 1 ≤ d) (hd' : 16 * B * D ^ 2 / c ≤ d)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5))
    (hL : 1 ≤ L) (hbig : 4 * s₀ ≤ L)
    (ψ : PacketProfile)
    (hv : Summable fun x => |packetWave ψ L x|)
    (hℓ : ∑' x, |packetWave ψ L x| ≤ D * L ^ (3 / 2 : ℝ))
    (hsmooth : ∀ (n : ℕ) [NeZero n], ∃ p : TorusField n,
      halfSmoothMatrix n (d * L) *ᵥ p = periodize n (packetWave ψ L) ∧
        sqNorm p ≤ E * sqNorm (periodize n (packetWave ψ L)))
    (hnorm : Tendsto (fun n : ℕ+ => sqNorm (periodize n (packetWave ψ L))) atTop (𝓝 1))
    (hV : c * L ^ alphaExp ε ≤ ∫ χ, fieldPairing (packetWave ψ L) χ ^ 2 ∂criticalLaw ε ⊤) :
    ∃ κ : ℝ, 0 < κ ∧ 3 / 5 * criticalIsingVariance ε (packetWave ψ L) ≤ criticalHeatBathPacket ε (packetWave ψ L) κ ∧
      1 / κ ≤ (64 * A * E * d ^ (2 * alphaExp ε) * (C * d) / c) *
      L ^ alphaExp ε * (criticalCost ε ⊤ s₀ L).toReal := by
  let r := d * L
  let V := ∫ χ, fieldPairing (packetWave ψ L) χ ^ 2 ∂criticalLaw ε ⊤
  let T := L ^ alphaExp ε
  change c * T ≤ V at hV
  have hL0 : 0 < L := one_pos.trans_le hL
  have ht : 0 < T := Real.rpow_pos_of_pos hL0 _
  have hV0 : 0 < V := (mul_pos hc ht).trans_le hV
  have hd0 : 0 < d := one_pos.trans_le hd
  have hLr : L ≤ r := le_mul_of_one_le_left hL0.le hd
  have hr := hbig.trans hLr
  have hr0 := hL0.trans_le hLr
  let N := (criticalCost ε ⊤ s₀ r).toReal
  have hN0 : 0 < N := cost_real_pos H hr
  let K := 64 * A * E * d ^ (2 * alphaExp ε)
  have hK : 0 < K := by dsimp [K]; positivity
  let κ := c / (K * N * T)
  have hκ : 0 < κ := div_pos hc (mul_pos (mul_pos hK hN0) ht)
  have hvar := (wavePacketResponseLimit ε hε ⊤ ENNReal.zero_lt_top ψ L hL).1
  have hres := ((heatBathResponseCriticalLimit ε hε).2 _ hv).1 κ hκ
  have hvar' := hvar.eventually (Ioi_mem_nhds (show 7 / 8 * V < V by linarith))
  have hsnd : Tendsto Prod.snd (criticalLimit ε ⊤) atTop := tendsto_snd.mono_left curry_le_prod
  have hnorm' := (hnorm.comp hsnd).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hresp : 3 / 5 * V ≤ criticalHeatBathPacket ε (packetWave ψ L) κ := by
    apply ge_of_tendsto hres
    filter_upwards [H.estimates r hr, cost_real_eventually H hr, hvar', hnorm'] with q HQ hN hvarq hnormq
    let M := ObsModel.mk ε ⊤ q.1 q.2 s₀
    let v := periodize q.2 (packetWave ψ L)
    let U := condVar M r v
    obtain ⟨p, hp, hpnorm⟩ := hsmooth q.2
    have hp' : M.smooth r *ᵥ p = v := hp
    have hp2 : sqNorm p ≤ 2 * E := hpnorm.trans ((mul_le_mul_of_nonneg_left hnormq.le hE.le).trans_eq (by ring))
    have hp0 : 0 ≤ sqNorm p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfar := HQ.farVar v
    have hl1 : ∑ z, |v z| ≤ D * L ^ (3 / 2 : ℝ) := (sum_abs_periodize_le q.2 hv).trans hℓ
    have herror := far_error hε hB hc hD hd hd' hL0 (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1
    change (∫ χ, fieldPairing v χ ^ 2 ∂torusLaw M.N ε ⊤ M.lam 0 0) - U ≤
      B * r ^ (-(3 - alphaExp ε)) * (∑ x, |v x|) ^ 2 at hfar
    have hU : 3 / 4 * V ≤ U := by
      have hh := hfar.trans herror
      change _ - U ≤ c / 16 * T at hh
      change 7 / 8 * V < ∫ χ, fieldPairing v χ ^ 2 ∂torusLaw M.N ε ⊤ M.lam 0 0 at hvarq
      linarith only [hh, hvarq, hV, hV0]
    have hU0 : 0 < U := (mul_pos (by norm_num) hV0).trans_le hU
    have hh := HQ.response p κ hκ
    rw [hp'] at hh
    have hsq := hh hU0
    change U ^ 2 ≤ torusHeatBathResponse ε q.1 q.2 κ v *
      (U + κ * (A * (M.cost r).toReal * r ^ (2 * alphaExp ε) * sqNorm p)) at hsq
    have hpow : r ^ (2 * alphaExp ε) = d ^ (2 * alphaExp ε) * T ^ 2 := by
      rw [show r = d * L from rfl, Real.mul_rpow hd0.le hL0.le,
        mul_comm (2 : ℝ), Real.rpow_mul hL0.le, Real.rpow_two]
    have hsmall : κ * (A * (M.cost r).toReal * r ^ (2 * alphaExp ε) * sqNorm p) ≤ U / 4 := by
      calc
        _ ≤ κ * (A * (2 * N) * r ^ (2 * alphaExp ε) * (2 * E)) := by
          gcongr
          exact hN.2
        _ = c / 16 * T := by
          rw [hpow]
          dsimp only [κ, K]
          field_simp [hN0.ne', ht.ne', hA.ne', hE.ne', (Real.rpow_pos_of_pos hd0 (2 * alphaExp ε)).ne']
          ring
        _ ≤ _ := by linarith only [hV, hU, hV0]
    have hden : 0 ≤ U + κ * (A * (M.cost r).toReal * r ^ (2 * alphaExp ε) * sqNorm p) := by positivity
    have hG : 0 ≤ torusHeatBathResponse ε q.1 q.2 κ v := by
      by_contra! hneg
      have h := mul_nonpos_of_nonpos_of_nonneg hneg.le hden
      nlinarith only [hsq, h, sq_pos_of_pos hU0]
    have hsq' := hsq.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hG)
    have hUle : 4 / 5 * U ≤ torusHeatBathResponse ε q.1 q.2 κ v := by
      apply le_of_mul_le_mul_right _ hU0
      nlinarith only [hsq']
    exact (by linarith only [hU, hUle] : 3 / 5 * V ≤ torusHeatBathResponse ε q.1 q.2 κ v)
  refine ⟨κ, hκ, hresp, ?_⟩
  have he : 1 / κ = K * N * T / c := by dsimp only [κ]; field_simp [hc.ne', hK.ne', hN0.ne', ht.ne']
  rw [he]
  have hgrowth := cost_real_growth H hC hbig hLr
  have hratio : r / L = d := by dsimp [r]; field_simp [hL0.ne']
  rw [hratio] at hgrowth
  calc
    _ = (K * T / c) * N := by ring
    _ ≤ (K * T / c) * (C * d * (criticalCost ε ⊤ s₀ L).toReal) :=
      mul_le_mul_of_nonneg_left hgrowth (by positivity)
    _ = _ := by dsimp only [K, T]; ring

end Phi44Eps.Proofs.HeatCost

namespace Phi44Eps.Proofs

open HeatCost

/-- The existence, uniqueness and estimates of the half-time of a wave packet (line 9471). -/
theorem heatBathCostPacket : Phi44Eps.HeatBathCost.partPacket.Stmt := by
  obtain ⟨c, L₀, eV, hc, hL₀, heV, hvar⟩ := wavePacketResponseVariance
  let d₀ := min (c / 4) (1 / 2)
  have hd₀ : 0 < d₀ := lt_min (by positivity) (by norm_num)
  have hd₁ : d₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hdC : d₀ ≤ c / 4 := min_le_left _ _
  obtain ⟨gb, hgb, r₀, C, hr₀, hC, H⟩ := common_inputs heV
  refine ⟨gb, hgb, r₀, fun s => 4 * C s ^ 6 / d₀ ^ 3, hr₀,
    fun s => div_pos (mul_pos (by norm_num) (pow_pos (hC s) 6)) (pow_pos hd₀ 3), ?_⟩
  intro Rs hRs
  obtain ⟨e, he, H⟩ := H Rs hRs
  refine ⟨e, he, fun ε he₀ he₁ s₀ hs ψ => ?_⟩
  obtain ⟨hε, hecap, H⟩ := H ε he₀ he₁
  obtain ⟨B, hB, H⟩ := H s₀ hs
  obtain ⟨D, hD, hnorms⟩ := packetWaveNorms ψ
  obtain ⟨_, _, hvar⟩ := hvar ψ
  let d := max 1 (16 * B * D ^ 2 / c)
  have hd : 1 ≤ d := le_max_left _ _
  have hd0 : 0 < d := one_pos.trans_le hd
  obtain ⟨E, hE, hsm⟩ := packetIsSmooth d hd0
  let Cg := 64 * C s₀ * E * d ^ (2 * alphaExp ε) * (C s₀ * d) / c
  have hCg : 0 < Cg := by dsimp only [Cg]; have := hC s₀; positivity
  refine ⟨Cg, hCg, ?_⟩
  have hpos := zero_pos H (hC s₀) hε
  have hlim := length_atTop H (hC s₀) hε
  obtain ⟨ρ, hρInst, hρ0, hρ⟩ := (heatBathResponseCriticalLimit ε hε).1.2
  have hcont := (stieltjes_facts hρ0 hρ).1
  have hLcont : ContinuousOn (responseLength ε (criticalHeatBathZero ε)) (Set.Ioi 0) :=
    hcont.rpow_const (fun k hk => Or.inl (hpos k hk).ne')
  have hbig := ((tendsto_const_mul_atTop_of_pos hd₀).2 tendsto_id).eventually
    (eventually_ge_atTop (max (responseLength ε (criticalHeatBathZero ε) 1) (2 * C s₀ * max (4 * s₀) (C s₀ * s₀))))
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (4 * s₀), hbig] with L hL hLbig hLlarge
  have hL1 := hL₀.trans hL
  obtain ⟨hv, hv1, _, _⟩ := hnorms L hL1
  have hvlow := (hvar ε he₀ hecap ⊤ ENNReal.zero_lt_top L hL).2.1
  have hV : 0 < criticalIsingVariance ε (packetWave ψ L) :=
    (mul_pos hc (Real.rpow_pos_of_pos (one_pos.trans_le hL1) _)).trans_le hvlow
  obtain ⟨hsmL, hnorm⟩ := hsm ψ L hL1
  obtain ⟨κ, hκ, hresp, htime⟩ := packet_response_large H (hC s₀) (hC s₀) hB hc hD hE hd (le_max_right _ _) hε hL1 hLbig ψ hv hv1 hsmL hnorm hvlow
  have hresp' : criticalIsingVariance ε (packetWave ψ L) / 2 < criticalHeatBathPacket ε (packetWave ψ L) κ := by linarith only [hresp, hV]
  obtain ⟨σ, hσInst, hσ0, hσ⟩ := ((heatBathResponseCriticalLimit ε hε).2 _ hv).2
  obtain ⟨hcPkt, hlimPkt, hantiPkt⟩ := stieltjes_facts hσ0 hσ
  have hanti := hantiPkt ⟨κ, hκ, (by linarith only [hV, hresp])⟩
  refine ⟨half_time_exists hκ hV hresp' hcPkt hlimPkt hanti, ?_⟩
  intro τ hτ
  have hlo := lower_packet_at H (hC s₀) hc hd₀ hd₁ hdC hε hpos hLcont hlim hL1
    ((le_max_left _ _).trans hLlarge) ((le_max_right _ _).trans hLlarge) (critical_schur H hε hv hnorm) hanti hvlow hτ.1 hτ.2
  have hrate : κ ≤ 1 / τ := by
    by_contra hn
    have h := hanti.antitoneOn (one_div_pos.mpr hτ.1) hκ (le_of_not_ge hn)
    linarith only [hresp, hτ.2, h, hV]
  have hup : τ ≤ 1 / κ :=
    (le_div_iff₀ hκ).2 (by have := (le_div_iff₀ hτ.1).1 hrate; linarith only [this])
  have hLp : 0 ≤ L ^ alphaExp ε := Real.rpow_nonneg (by linarith) _
  constructor
  · rw [← ENNReal.ofReal_toReal (H.costFinite L hLbig).ne, ← ENNReal.ofReal_mul hLp]
    exact ENNReal.ofReal_le_ofReal hlo
  · rw [← ENNReal.ofReal_toReal (H.costFinite L hLbig).ne, ← ENNReal.ofReal_mul (mul_nonneg hCg.le hLp)]
    exact ENNReal.ofReal_le_ofReal (hup.trans htime)

end Phi44Eps.Proofs
