module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.S18A.Spins.Mobility
import Phi44Eps.Proofs.S15.Packet.Variance
import Phi44Eps.Proofs.S15.Packet.HalfTime
import Phi44Eps.Proofs.S15.Packet.Limit
import Phi44Eps.Proofs.S15.Rate.Main
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S15.Spectrum.Mobility
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.Foundations.PacketWave.Targets
import Phi44Eps.Proofs.S18A.ToSpins.Packet
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proposition 18.6, the wave packet
Paper lines 7978–7991. The Schur bound and the lower bound on the inverse
mobility give the lower bound for the half-time. At a large multiple of
the packet length, most of its variance remains after conditioning,
so (e.exist.resp) gives the upper bound.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Matrix

namespace Phi44Eps.Proofs.SpinCost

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

section Dynamics

variable {ε : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field}

private theorem lower_packet_at {C A B s₀ c d L τ : ℝ} (H : Inputs C ε g s₀ A B)
    (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hd1 : d ≤ 1) (hdc : d ≤ c / 4)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤)
    (hφ : IsCriticalDynamics ε g W φ P)
    (hcont : ContinuousOn (relaxLength ε φ P) (Set.Ioi 0))
    (hlim : Tendsto (relaxLength ε φ P) (𝓝[>] 0) atTop)
    (hL : 1 ≤ L) (hl : relaxLength ε φ P 1 ≤ d * L)
    (hbig : 2 * max (4 * s₀) (C * s₀) ≤ d * L)
    {v : Field} (hv : Summable fun x => |v x|) (hv2 : ∑' x, v x ^ 2 = 1)
    (hanti : StrictAntiOn (fun κ => responseForm φ P κ v) (Set.Ioi 0))
    {V : ℝ} (hV : c * L ^ alphaExp ε ≤ V)
    (hτ : 0 < τ) (hhalf : responseForm φ P (1 / τ) v = 1 / 2 * V) :
    L ^ alphaExp ε * (criticalCost ε g s₀ L).toReal ≤ (4 * C ^ 3 / d ^ 3) * τ := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hpow : 0 < L ^ alphaExp ε := Real.rpow_pos_of_pos hL0 _
  obtain ⟨κ, hκ, hlκ⟩ := exists_rate_of_length hcont hlim hl
  obtain ⟨σ, hσ⟩ := (responseSpectrum ε hε g hg hg').2 Ω P W φ hφ v hv
  obtain ⟨ha, _, haeq⟩ := mobility_facts hε hg hg' hφ hκ
  have hresp := (hσ.schur κ hκ).2
  rw [hv2, one_mul, ← (mobilityOfResponse ε hε g hg hg' Ω P W φ hφ κ hκ).2.2, hlκ] at hresp
  have hdα : d ^ alphaExp ε ≤ d := by
    nth_rw 2 [← Real.rpow_one d]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (alpha_range hε).1
  have hpow' : (d * L) ^ alphaExp ε ≤ c / 4 * L ^ alphaExp ε := by
    rw [Real.mul_rpow hd.le hL0.le]
    exact mul_le_mul_of_nonneg_right (hdα.trans hdc) hpow.le
  have hsmall : responseForm φ P κ v < V / 2 := by
    have := mul_pos hc hpow
    linarith only [hresp, hpow', hV, this]
  have hrate : 1 / τ ≤ κ := by
    by_contra hn
    have h := hanti.antitoneOn hκ (one_div_pos.mpr hτ) (le_of_not_ge hn)
    linarith only [hhalf, hsmall, h]
  have htime : 1 / κ ≤ τ :=
    (div_le_iff₀ hκ).2 (by have := (div_le_iff₀ hτ).1 hrate; linarith only [this])
  have heq : 1 / κ = invMobility φ P κ * (d * L) ^ alphaExp ε := by
    rw [haeq, hlκ]
    have hp := Real.rpow_pos_of_pos (mul_pos hd hL0) (alphaExp ε)
    field_simp [hκ.ne', hp.ne']
  rw [heq, Real.mul_rpow hd.le hL0.le] at htime
  have hdα' : d ^ 2 ≤ d ^ alphaExp ε := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (alpha_range hε).2.le
  have htime' : invMobility φ P κ * (d ^ 2 * L ^ alphaExp ε) ≤ τ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdα' hpow.le) ha.le).trans htime
  have hs := H.start
  have hR : 4 * s₀ ≤ d * L := by
    have := le_max_left (4 * s₀) (C * s₀)
    linarith only [hbig, this, hs]
  have hRL : d * L ≤ L := mul_le_of_le_one_left hL0.le hd1
  have hlow := lower_mobility_at H hC hε hg hg' hφ hκ (by rwa [hlκ])
  rw [hlκ] at hlow
  have hG := cost_real_growth H hC hR hRL
  have hratio : L / (d * L) = 1 / d := by field_simp [hL0.ne', hd.ne']
  rw [hratio] at hG
  have hcost : (criticalCost ε g s₀ L).toReal ≤ (4 * C ^ 3 / d) * invMobility φ P κ := by
    refine hG.trans ((mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ C * (1 / d))).trans_eq ?_)
    ring
  calc
    _ ≤ L ^ alphaExp ε * (4 * C ^ 3 / d * invMobility φ P κ) :=
      mul_le_mul_of_nonneg_left hcost hpow.le
    _ = (4 * C ^ 3 / d ^ 3) * (invMobility φ P κ * (d ^ 2 * L ^ alphaExp ε)) := by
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

private theorem upper_packet_at {C A B s₀ c D d E L τ : ℝ} (H : Inputs C ε g s₀ A B)
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hD : 0 < D) (hE : 0 < E)
    (hd : 1 ≤ d) (hd' : 16 * B * D ^ 2 / c ≤ d)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤)
    (hφ : IsCriticalDynamics ε g W φ P)
    (hL : 1 ≤ L) (hbig : 4 * s₀ ≤ L)
    (ψ : PacketProfile)
    (hv : Summable fun x => |packetWave ψ L x|)
    (hℓ : ∑' x, |packetWave ψ L x| ≤ D * L ^ (3 / 2 : ℝ))
    (hsmooth : ∀ (n : ℕ) [NeZero n], ∃ p : TorusField n,
      halfSmoothMatrix n (d * L) *ᵥ p = periodize n (packetWave ψ L) ∧
        sqNorm p ≤ E * sqNorm (periodize n (packetWave ψ L)))
    (hnorm : Tendsto (fun n : ℕ+ => sqNorm (periodize n (packetWave ψ L))) atTop (𝓝 1))
    (hanti : StrictAntiOn (fun κ => responseForm φ P κ (packetWave ψ L)) (Set.Ioi 0))
    (hV : c * L ^ alphaExp ε ≤ ∫ χ, fieldPairing (packetWave ψ L) χ ^ 2 ∂criticalLaw ε g)
    (hτ : 0 < τ)
    (hhalf : responseForm φ P (1 / τ) (packetWave ψ L) =
      1 / 2 * (∫ χ, fieldPairing (packetWave ψ L) χ ^ 2 ∂criticalLaw ε g)) :
    τ ≤ (64 * A * E * d ^ (2 * alphaExp ε) * (C * d) / c) *
      L ^ alphaExp ε * (criticalCost ε g s₀ L).toReal := by
  let r := d * L
  let V := ∫ χ, fieldPairing (packetWave ψ L) χ ^ 2 ∂criticalLaw ε g
  let T := L ^ alphaExp ε
  change c * T ≤ V at hV
  change responseForm φ P (1 / τ) (packetWave ψ L) = 1 / 2 * V at hhalf
  have hL0 : 0 < L := one_pos.trans_le hL
  have ht : 0 < T := Real.rpow_pos_of_pos hL0 _
  have hV0 : 0 < V := (mul_pos hc ht).trans_le hV
  have hd0 : 0 < d := one_pos.trans_le hd
  have hLr : L ≤ r := le_mul_of_one_le_left hL0.le hd
  have hr := hbig.trans hLr
  have hr0 := hL0.trans_le hLr
  let N := (criticalCost ε g s₀ r).toReal
  have hN0 : 0 < N := cost_real_pos H hr
  let K := 64 * A * E * d ^ (2 * alphaExp ε)
  have hK : 0 < K := by dsimp [K]; positivity
  let κ := c / (K * N * T)
  have hκ : 0 < κ := div_pos hc (mul_pos (mul_pos hK hN0) ht)
  have hvar := (wavePacketResponseLimit ε hε g hg ψ L hL).1
  have hres := (wavePacketResponseLimit ε hε g hg ψ L hL).2 hg' Ω P W φ hφ κ hκ
  have hvar' := hvar.eventually (Ioi_mem_nhds (show 7 / 8 * V < V by linarith))
  have hsnd : Tendsto Prod.snd (criticalLimit ε g) atTop := tendsto_snd.mono_left curry_le_prod
  have hnorm' := (hnorm.comp hsnd).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hresp : 3 / 5 * V ≤ responseForm φ P κ (packetWave ψ L) := by
    apply ge_of_tendsto hres
    filter_upwards [H.estimates r hr, cost_real_eventually H hr, hvar', hnorm'] with q HQ hN hvarq hnormq
    let M := ObsModel.mk ε g q.1 q.2 s₀
    let v := periodize q.2 (packetWave ψ L)
    let U := condVar M r v
    obtain ⟨p, hp, hpnorm⟩ := hsmooth q.2
    have hp' : M.smooth r *ᵥ p = v := hp
    have hp2 : sqNorm p ≤ 2 * E := hpnorm.trans ((mul_le_mul_of_nonneg_left hnormq.le hE.le).trans_eq (by ring))
    have hp0 : 0 ≤ sqNorm p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfar := HQ.farVar v
    have hl1 : ∑ z, |v z| ≤ D * L ^ (3 / 2 : ℝ) := (sum_abs_periodize_le q.2 hv).trans hℓ
    have herror := far_error hε hB hc hD hd hd' hL0 (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1
    change (∫ χ, fieldPairing v χ ^ 2 ∂torusLaw M.N ε g M.lam 0 0) - U ≤
      B * r ^ (-(3 - alphaExp ε)) * (∑ x, |v x|) ^ 2 at hfar
    have hU : 3 / 4 * V ≤ U := by
      have hh := hfar.trans herror
      change _ - U ≤ c / 16 * T at hh
      change 7 / 8 * V < ∫ χ, fieldPairing v χ ^ 2 ∂torusLaw M.N ε g M.lam 0 0 at hvarq
      linarith only [hh, hvarq, hV, hV0]
    have hU0 : 0 < U := (mul_pos (by norm_num) hV0).trans_le hU
    have hh := HQ.response p κ hκ
    rw [hp'] at hh
    have hsq := hh hU0
    change U ^ 2 ≤ torusSpinResponse ε g q.1 q.2 κ v *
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
    have hG : 0 ≤ torusSpinResponse ε g q.1 q.2 κ v := by
      by_contra! hneg
      have h := mul_nonpos_of_nonpos_of_nonneg hneg.le hden
      nlinarith only [hsq, h, sq_pos_of_pos hU0]
    have hsq' := hsq.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hG)
    have hUle : 4 / 5 * U ≤ torusSpinResponse ε g q.1 q.2 κ v := by
      apply le_of_mul_le_mul_right _ hU0
      nlinarith only [hsq']
    exact (by linarith only [hU, hUle] : 3 / 5 * V ≤ torusSpinResponse ε g q.1 q.2 κ v)
  have hrate : κ ≤ 1 / τ := by
    by_contra hn
    have h := hanti.antitoneOn (one_div_pos.mpr hτ) hκ (le_of_not_ge hn)
    linarith only [hresp, hhalf, h, hV0]
  have htime : τ ≤ 1 / κ :=
    (le_div_iff₀ hκ).2 (by have := (le_div_iff₀ hτ).1 hrate; linarith only [this])
  have he : 1 / κ = K * N * T / c := by dsimp only [κ]; field_simp [hc.ne', hK.ne', hN0.ne', ht.ne']
  rw [he] at htime
  have hgrowth := cost_real_growth H hC hbig hLr
  have hratio : r / L = d := by dsimp [r]; field_simp [hL0.ne']
  rw [hratio] at hgrowth
  calc
    _ ≤ K * N * T / c := htime
    _ = (K * T / c) * N := by ring
    _ ≤ (K * T / c) * (C * d * (criticalCost ε g s₀ L).toReal) :=
      mul_le_mul_of_nonneg_left hgrowth (by positivity)
    _ = _ := by dsimp only [K, T]; ring

end Dynamics

end Phi44Eps.Proofs.SpinCost

namespace Phi44Eps.Proofs

open SpinCost

/-- Proposition 18.6, the two bounds for the wave-packet half-time. -/
theorem spinDynamicsCostPacket_of (h1 : Phi44Eps.UncutRate.Stmt) (h2 : Phi44Eps.CriticalCostComparison.Stmt) :
    Phi44Eps.SpinDynamicsCost.partPacket.Stmt := by
  obtain ⟨c, L₀, eV, hc, hL₀, heV, hvar⟩ := wavePacketResponseVariance
  obtain ⟨eH, heH, hhalf⟩ := wavePacketResponseHalfTime
  obtain ⟨eR, heR, hrate⟩ := responseRateDependenceCritical
  let cap := min eV (min eH eR)
  have hcap : 0 < cap := lt_min heV (lt_min heH heR)
  let d₀ := min (c / 4) (1 / 2)
  have hd₀ : 0 < d₀ := lt_min (by positivity) (by norm_num)
  have hd₁ : d₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hdC : d₀ ≤ c / 4 := min_le_left _ _
  obtain ⟨gb, hgb, r₀, C, hr₀, hC, H⟩ := common_inputs h1 h2 hcap
  refine ⟨gb, hgb, r₀, fun s => 4 * C s ^ 3 / d₀ ^ 3, hr₀,
    fun s => div_pos (mul_pos (by norm_num) (pow_pos (hC s) 3)) (pow_pos hd₀ 3), ?_⟩
  intro Rs hRs
  obtain ⟨e, he, H⟩ := H Rs hRs
  refine ⟨e, he, fun ε he₀ he₁ g s₀ hg hg' hs ψ => ?_⟩
  obtain ⟨hε, hecap, H⟩ := H ε he₀ he₁
  have heV' := hecap.trans_le (min_le_left eV (min eH eR))
  have heH' := hecap.trans_le ((min_le_right eV (min eH eR)).trans (min_le_left _ _))
  have heR' := hecap.trans_le ((min_le_right eV (min eH eR)).trans (min_le_right _ _))
  obtain ⟨A, B, hA, hB, H⟩ := H g s₀ hg hg' hs
  obtain ⟨D, hD, hnorms⟩ := packetWaveNorms ψ
  obtain ⟨_, _, hvar⟩ := hvar ψ
  let d := max 1 (16 * B * D ^ 2 / c)
  have hd : 1 ≤ d := le_max_left _ _
  have hd0 : 0 < d := one_pos.trans_le hd
  obtain ⟨E, hE, hsm⟩ := packetIsSmooth d hd0
  let Cg := 64 * A * E * d ^ (2 * alphaExp ε) * (C s₀ * d) / c
  have hCg : 0 < Cg := by dsimp only [Cg]; have := hC s₀; positivity
  refine ⟨Cg, hCg, fun Ω _ P _ W φ hφ => ?_⟩
  obtain ⟨hResp, hcont, _, _, hlim⟩ := hrate ε he₀ heR' g hg hg' Ω P W φ hφ
  have hbig := ((tendsto_const_mul_atTop_of_pos hd₀).2 tendsto_id).eventually
    (eventually_ge_atTop (max (relaxLength ε φ P 1) (2 * max (4 * s₀) (C s₀ * s₀))))
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (4 * s₀), hbig] with L hL hLbig hLlarge
  intro τ hτ
  have hL1 := hL₀.trans hL
  obtain ⟨hv, hv1, hv2, _⟩ := hnorms L hL1
  have hv0 : packetWave ψ L ≠ 0 := by
    intro heq
    simp [heq] at hv2
  have hanti := (hResp (packetWave ψ L) hv hv0).2.1
  have hV := (hvar ε he₀ heV' g hg L hL).2.1
  have hhalf' := ((hhalf ε he₀ heH' g hg hg' Ω P W φ hφ ψ L hL1).2.2.2.2 τ hτ.pos).1.1 hτ
  obtain ⟨hsmL, hnorm⟩ := hsm ψ L hL1
  have hlo := lower_packet_at H (hC s₀) hc hd₀ hd₁ hdC hε hg hg' hφ hcont hlim hL1
    ((le_max_left _ _).trans hLlarge) ((le_max_right _ _).trans hLlarge) hv hv2 hanti hV hτ.pos hhalf'
  have hup := upper_packet_at H (hC s₀) hA hB hc hD hE hd (le_max_right _ _) hε hg hg' hφ hL1
    hLbig ψ hv hv1 hsmL hnorm hanti hV hτ.pos hhalf'
  have hLp : 0 ≤ L ^ alphaExp ε := Real.rpow_nonneg (by linarith) _
  constructor
  · rw [← ENNReal.ofReal_toReal (H.costFinite L hLbig).ne, ← ENNReal.ofReal_mul hLp]
    exact ENNReal.ofReal_le_ofReal hlo
  · rw [← ENNReal.ofReal_toReal (H.costFinite L hLbig).ne, ← ENNReal.ofReal_mul (mul_nonneg hCg.le hLp)]
    exact ENNReal.ofReal_le_ofReal hup

end Phi44Eps.Proofs
