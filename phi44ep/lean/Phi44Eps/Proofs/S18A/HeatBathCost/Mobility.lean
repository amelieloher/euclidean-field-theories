module

public import Phi44Eps.Proofs.S18A.HeatBathCost.Inputs
import Phi44Eps.Proofs.S18A.HeatBath.CriticalLimit
import Phi44Eps.Proofs.S18A.HeatBath.Schur
import Phi44Eps.Proofs.S18A.ToIsing.ShortLength
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The inverse mobility of the heat-bath dynamics, paper lines 9461 and 9465–9471. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Matrix

namespace Phi44Eps.Proofs.HeatCost

theorem cost_real_pos {C ε s₀ A B : ℝ} {g : ℝ≥0∞}
    (H : Inputs C ε g s₀ A B) {r : ℝ} (hr : 4 * s₀ ≤ r) :
    0 < (criticalCost ε g s₀ r).toReal := ENNReal.toReal_pos (H.costPos r hr).ne' (H.costFinite r hr).ne

theorem cost_real_growth {C ε s₀ A B : ℝ} {g : ℝ≥0∞}
    (H : Inputs C ε g s₀ A B) (hC : 0 < C) {r R : ℝ} (hr : 4 * s₀ ≤ r) (hR : r ≤ R) :
    (criticalCost ε g s₀ R).toReal ≤ C * (R / r) * (criticalCost ε g s₀ r).toReal := by
  have hs := H.start
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H.costFinite r hr).ne)
    (H.growth r R hr hR)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC.le (div_nonneg (by linarith) (by linarith)))] at h
  exact h

theorem cost_real_eventually {C ε s₀ A B : ℝ} {g : ℝ≥0∞}
    (H : Inputs C ε g s₀ A B) {r : ℝ} (hr : 4 * s₀ ≤ r) :
    CloseToCriticality ε g fun lam n =>
      (ObsModel.mk ε g lam n s₀).cost r < ⊤ ∧
      ((ObsModel.mk ε g lam n s₀).cost r).toReal ≤ 2 * (criticalCost ε g s₀ r).toReal := by
  have hpos := cost_real_pos H hr
  have hlt : criticalCost ε g s₀ r < ENNReal.ofReal (2 * (criticalCost ε g s₀ r).toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (H.costFinite r hr).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  refine (eventually_cost_lt hlt).mono fun lam n h => ⟨h.trans ENNReal.ofReal_lt_top, ?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
  rwa [ENNReal.toReal_ofReal (by positivity)] at hh

theorem length_power {ε G : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hG : 0 < G) :
    (G ^ (1 / alphaExp ε)) ^ alphaExp ε = G := by
  have ha : 0 < alphaExp ε := one_pos.trans_le (alpha_range hε).1
  rw [← Real.rpow_mul hG.le, one_div_mul_cancel ha.ne', Real.rpow_one]

private theorem zero_variance_lower {M : ObsModel} {r A B : ℝ} (H : TorusEstimates M r A B)
    (hε : M.ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hr : 0 < r) :
    (1 / 2) * r ^ M.α ≤ condVar M r (zeroWave M.N) := by
  have hc : 0 < cutMass M.ε r := by
    rw [cutMass]
    exact div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos (by linarith [(alpha_range hε).2]))
  have hV : 0 < condVar M r (zeroWave M.N) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hc.le h
    linarith only [this, H.zeroVar]
  have h := H.zeroVar.trans (mul_le_mul_of_nonneg_right (ToIsing.cutMass_le ⟨hε.1.le, hε.2⟩ hr) hV.le)
  rw [Real.rpow_neg hr.le, inv_mul_eq_div] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).1 h

private theorem lower_response_zero {ε C s₀ A B r κ : ℝ} (H : Inputs C ε ⊤ s₀ A B)
    (hA : 0 < A) (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hr : 4 * s₀ ≤ r) (hκ : 0 < κ) :
    let t := (1 / 2) * r ^ alphaExp ε
    let S := A * (2 * (criticalCost ε ⊤ s₀ r).toReal) * r ^ (2 * alphaExp ε)
    t / (1 + κ * S / t) ≤ criticalHeatBathZero ε κ := by
  intro t S
  have hr0 : 0 < r := by linarith [H.start]
  have ht : 0 < t := mul_pos (by norm_num) (Real.rpow_pos_of_pos hr0 _)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  apply ge_of_tendsto ((heatBathResponseCriticalLimit ε hε).1.1 κ hκ)
  filter_upwards [H.estimates r hr, cost_real_eventually H hr] with q HQ hN
  let M := ObsModel.mk ε ⊤ q.1 q.2 s₀
  let V := condVar M r (zeroWave M.N)
  let G := torusHeatBathResponse ε q.1 q.2 κ (zeroWave q.2)
  have hV : t ≤ V := zero_variance_lower HQ hε hr0
  have hV0 := ht.trans_le hV
  have h := HQ.response (zeroWave M.N) κ hκ
  rw [smooth_zero_wave, normSq_zero_wave, mul_one] at h
  have hsq := h hV0
  have hG : 0 ≤ G := (heatBathResponseSchur ε hε q.1 q.2 (neg_pos.1 (HQ.admissible.param.2 rfl)) κ (zeroWave q.2) hκ).1
  have hsup : κ * (A * (M.cost r).toReal * r ^ (2 * alphaExp ε)) ≤ κ * S := by
    dsimp only [S]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN.2 hA.le) (Real.rpow_nonneg hr0.le _)) hκ.le
  have hsq' := hsq.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsup) hG)
  have hden : V + κ * S ≤ V * (1 + κ * S / t) := by
    have h' := mul_le_mul_of_nonneg_right hV (div_nonneg (mul_nonneg hκ.le hS) ht.le)
    rw [show t * (κ * S / t) = κ * S by field_simp [ht.ne']] at h'
    linarith only [h']
  have hsq'' := hsq'.trans (mul_le_mul_of_nonneg_left hden hG)
  have hG' : V ≤ G * (1 + κ * S / t) := by
    apply le_of_mul_le_mul_right _ hV0
    nlinarith only [hsq'']
  exact (div_le_iff₀ (by positivity)).2 (hV.trans hG')

theorem zero_pos {ε C s₀ A B : ℝ} (H : Inputs C ε ⊤ s₀ A B) (hA : 0 < A)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (κ : ℝ) (hκ : 0 < κ) : 0 < criticalHeatBathZero ε κ := by
  have hr : 0 < 4 * s₀ := by linarith [H.start]
  have h := lower_response_zero H hA hε (r := 4 * s₀) le_rfl hκ
  exact lt_of_lt_of_le (by dsimp only at h; positivity) h

theorem length_atTop {ε C s₀ A B : ℝ} (H : Inputs C ε ⊤ s₀ A B) (hA : 0 < A)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) : Tendsto (responseLength ε (criticalHeatBathZero ε)) (𝓝[>] 0) atTop := by
  have ha : 0 < alphaExp ε := one_pos.trans_le (alpha_range hε).1
  have hlim : Tendsto (criticalHeatBathZero ε) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun a => ?_
    obtain ⟨r, hr, hpow⟩ := ((eventually_ge_atTop (4 * s₀)).and ((tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (4 * a)))).exists
    let t := (1 / 2) * r ^ alphaExp ε
    let S := A * (2 * (criticalCost ε ⊤ s₀ r).toReal) * r ^ (2 * alphaExp ε)
    have hr0 : 0 < r := by linarith [H.start]
    have ht : 0 < t := mul_pos (by norm_num) (Real.rpow_pos_of_pos hr0 _)
    have hS : 0 ≤ S := by dsimp [S]; positivity
    have hsmall : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ < t / (S + 1) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hsmall, self_mem_nhdsWithin] with κ hκ' hκ
    have hk : 0 < κ := hκ
    have hkS : κ * S ≤ t := by
      have := (lt_div_iff₀ (by positivity : 0 < S + 1)).1 hκ'
      nlinarith only [this, hk]
    have hden : 1 + κ * S / t ≤ 2 := by
      have := (div_le_one ht).2 hkS
      linarith only [this]
    have hb := lower_response_zero H hA hε hr hk
    change t / (1 + κ * S / t) ≤ _ at hb
    have hh := (div_le_div_of_nonneg_left ht.le (by positivity : 0 < 1 + κ * S / t) hden).trans hb
    exact (show a ≤ t / 2 by dsimp [t]; linarith only [hpow]).trans hh
  exact (tendsto_rpow_atTop (one_div_pos.2 ha)).comp hlim

theorem lower_mobility_at {ε C s₀ A B κ : ℝ} (H : Inputs C ε ⊤ s₀ A B) (hC : 0 < C)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hκ : 0 < κ) (hpos : 0 < criticalHeatBathZero ε κ)
    (hL : 2 * C * max (4 * s₀) (C * s₀) ≤ responseLength ε (criticalHeatBathZero ε) κ) :
    (criticalCost ε ⊤ s₀ (responseLength ε (criticalHeatBathZero ε) κ)).toReal ≤ 4 * C ^ 5 * responseInvMobility (criticalHeatBathZero ε) κ := by
  let L := responseLength ε (criticalHeatBathZero ε) κ
  let R := L / (2 * C)
  let a := responseInvMobility (criticalHeatBathZero ε) κ
  have hL0 : 0 < L := Real.rpow_pos_of_pos hpos _
  have ha : 0 < a := inv_pos.mpr (mul_pos hκ hpos)
  have hmax : max (4 * s₀) (C * s₀) ≤ R := (le_div_iff₀ (by positivity)).2 (by linarith only [hL])
  have hR : 4 * s₀ ≤ R := (le_max_left _ _).trans hmax
  have hRu : C * s₀ ≤ R := (le_max_right _ _).trans hmax
  have hRL : R ≤ L := (div_le_iff₀ (by positivity)).2 (by nlinarith only [H.const_ge, hL0])
  have hCR : C * R < L := by dsimp [R]; field_simp [hC.ne']; linarith only [hL0]
  have hresp := (heatBathResponseCriticalLimit ε hε).1.1 κ hκ
  have hlen := hresp.rpow_const (p := 1 / alphaExp ε) (Or.inl hpos.ne')
  have hmob := (tendsto_const_nhds.mul hresp).inv₀ (mul_pos hκ hpos).ne'
  have hcost : criticalCost ε ⊤ s₀ R ≤ ENNReal.ofReal (2 * C ^ 3 * a) := by
    apply criticalCost_le_const
    filter_upwards [H.uncut R hRu, hlen.eventually (Ioi_mem_nhds hCR), hmob.eventually (Iio_mem_nhds (show a < 2 * a by linarith))] with q hU hLL hA
    let M := ObsModel.mk ε ⊤ q.1 q.2 s₀
    obtain ⟨hM, htrans, k, hk, hkR, hkcost⟩ := hU
    let LH := responseLength ε (fun q' => torusHeatBathResponse ε q.1 q.2 q' (zeroWave q.2)) κ
    let GH := torusHeatBathResponse ε q.1 q.2 κ (zeroWave q.2)
    have hlt : M.length ⊤ k < M.length ⊤ κ := by
      have hh := htrans κ hκ
      change C * R < LH at hLL
      change LH ≤ C * M.length ⊤ κ at hh
      exact hkR.trans_lt (lt_of_mul_lt_mul_left (hLL.trans_le hh) hC.le)
    obtain ⟨hb, _, hrate, _, hm, _, _⟩ := lengthBijection M hM ⊤ le_top
    have hm' := hm (hb.mapsTo hk) (hb.mapsTo hκ) hlt.le
    rw [ObsModel.invMobAt_eq, ObsModel.invMobAt_eq, hrate _ hk, hrate _ hκ] at hm'
    have hGH0 := (heatBathResponseSchur ε hε q.1 q.2 (neg_pos.1 (hM.param.2 rfl)) κ (zeroWave q.2) hκ).1
    have hGH : 0 < GH := by
      by_contra! hh
      have hz : GH = 0 := le_antisymm hh hGH0
      have hzero : LH = 0 := by dsimp [LH, responseLength]; rw [show torusHeatBathResponse ε q.1 q.2 κ (zeroWave q.2) = 0 from hz, Real.zero_rpow (one_div_ne_zero (show alphaExp ε ≠ 0 from (one_pos.trans_le (alpha_range hε).1).ne'))]
      have hR0 : 0 < R := by linarith [H.start]
      change C * R < LH at hLL
      rw [hzero] at hLL
      exact (not_lt_of_ge (mul_nonneg hC.le hR0.le)) hLL
    have hobs := lengthSlopes M hM ⊤ le_top κ hκ
    have hp : GH ≤ C ^ 2 * M.zeroResponse ⊤ κ := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg hGH.le _) (htrans κ hκ) (by linarith [(alpha_range hε).1] : 0 ≤ alphaExp ε)
      change (GH ^ (1 / alphaExp ε)) ^ alphaExp ε ≤ (C * M.length ⊤ κ) ^ alphaExp ε at hh
      have hobs' : M.length ⊤ κ ^ alphaExp ε = M.zeroResponse ⊤ κ := hobs.2.1
      rw [length_power hε hGH, Real.mul_rpow hC.le hobs.1.le, hobs'] at hh
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by rw [← hobs.2.1]; exact Real.rpow_nonneg hobs.1.le _))
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le H.const_ge (alpha_range hε).2.le
    have hMpos : 0 < M.zeroResponse ⊤ κ := by rw [← hobs.2.1]; exact Real.rpow_pos_of_pos hobs.1 _
    have hm'' : M.invMob ⊤ κ ≤ C ^ 2 * (κ * GH)⁻¹ := by
      change (κ * M.zeroResponse ⊤ κ)⁻¹ ≤ _
      apply (inv_le_iff_one_le_mul₀ (mul_pos hκ hMpos)).2
      have hp' := mul_le_mul_of_nonneg_left hp hκ.le
      have hh := (le_div_iff₀ (mul_pos hκ hGH)).2 (show 1 * (κ * GH) ≤ (C ^ 2 * (κ * M.zeroResponse ⊤ κ)) by simpa only [one_mul, mul_left_comm] using hp')
      simpa only [one_mul, div_eq_mul_inv, mul_right_comm] using hh
    refine hkcost.trans (ENNReal.ofReal_le_ofReal ?_)
    have hA' : (κ * GH)⁻¹ ≤ 2 * a := hA.le
    calc
      _ ≤ C * (C ^ 2 * (κ * GH)⁻¹) := mul_le_mul_of_nonneg_left (hm'.trans hm'') hC.le
      _ ≤ C * (C ^ 2 * (2 * a)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA' (sq_nonneg _)) hC.le
      _ = _ := by ring
  have hcost' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
  rw [ENNReal.toReal_ofReal (by positivity)] at hcost'
  have hgr := cost_real_growth H hC hR hRL
  have hrati : L / R = 2 * C := by dsimp [R]; field_simp [hL0.ne', hC.ne']
  rw [hrati] at hgr
  exact hgr.trans ((mul_le_mul_of_nonneg_left hcost' (by positivity : 0 ≤ C * (2 * C))).trans_eq (by ring))

private theorem inverse_bound {V G κ A N b t : ℝ} (hV : 0 < V) (_hG : 0 ≤ G)
    (hκ : 0 < κ) (hA : 0 < A) (hN : 0 ≤ N) (hb : 0 < b) (ht : 0 < t)
    (hlo : b * t ≤ V) (hhi : G ≤ V / 2)
    (h : V ^ 2 ≤ G * (V + κ * (A * N * t ^ 2))) :
    (κ * G)⁻¹ ≤ 2 * A * N / b ^ 2 := by
  have hden : 0 ≤ V + κ * (A * N * t ^ 2) := by positivity
  have hG' : 0 < G := by
    by_contra hn
    have hneg := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hden
    nlinarith only [h, hneg, sq_pos_of_pos hV]
  have h1 := mul_le_mul_of_nonneg_right hhi hV.le
  have h2 := pow_le_pow_left₀ (mul_nonneg hb.le ht.le) hlo 2
  have h3 : b ^ 2 * t ^ 2 ≤ (2 * A * N * (κ * G)) * t ^ 2 := by
    nlinarith only [h, h1, h2]
  have h4 := le_of_mul_le_mul_right h3 (sq_pos_of_pos ht)
  apply (inv_le_iff_one_le_mul₀ (mul_pos hκ hG')).2
  -- Cancel the positive square of the lower variance constant.
  have h5 : 1 ≤ (2 * A * N * (κ * G)) / b ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hb)).2 (by simpa only [one_mul] using h4)
  simpa only [div_mul_eq_mul_div, mul_comm (κ * G), mul_assoc] using h5

private theorem upper_mobility_at {ε : ℝ}
    {C s₀ A B b d : ℝ} (H : Inputs C ε ⊤ s₀ A B) (hC : 0 < C) (hA : 0 < A)
    (hb : b = 1 / 2) (hb0 : 0 < b) (hd : 1 ≤ d) (hd' : 4 / b ≤ d)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5))
    (hpos : ∀ κ : ℝ, 0 < κ → 0 < criticalHeatBathZero ε κ) {κ : ℝ} (hκ : 0 < κ)
    (hL : 4 * s₀ ≤ responseLength ε (criticalHeatBathZero ε) κ) :
    responseInvMobility (criticalHeatBathZero ε) κ ≤ (4 * A / b ^ 2 * (C * d)) *
      (criticalCost ε ⊤ s₀ (responseLength ε (criticalHeatBathZero ε) κ)).toReal := by
  let L := responseLength ε (criticalHeatBathZero ε) κ
  let r := d * L
  have hL0 : 0 < L := Real.rpow_pos_of_pos (hpos κ hκ) _
  have hLr : L ≤ r := le_mul_of_one_le_left hL0.le hd
  have hr := hL.trans hLr
  have hr0 : 0 < r := hL0.trans_le hLr
  have ht := Real.rpow_pos_of_pos hr0 (alphaExp ε)
  have hLpow := Real.rpow_pos_of_pos hL0 (alphaExp ε)
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  have h4 : 4 * L ^ alphaExp ε ≤ b * r ^ alphaExp ε := by
    have h1 := (div_le_iff₀ hb0).1 hd'
    have h2 : d ≤ d ^ alphaExp ε := by
      nth_rw 1 [← Real.rpow_one d]
      exact Real.rpow_le_rpow_of_exponent_le hd (alpha_range hε).1
    rw [show r = d * L from rfl, Real.mul_rpow hd0.le hL0.le]
    calc
      _ ≤ (d * b) * L ^ alphaExp ε := mul_le_mul_of_nonneg_right h1 hLpow.le
      _ ≤ (d ^ alphaExp ε * b) * L ^ alphaExp ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hb0.le) hLpow.le
      _ = _ := by ring
  have hresp := (heatBathResponseCriticalLimit ε hε).1.1 κ hκ
  have hmob := (tendsto_const_nhds.mul hresp).inv₀ (mul_pos hκ (hpos κ hκ)).ne'
  have heq : L ^ alphaExp ε = criticalHeatBathZero ε κ := length_power hε (hpos κ hκ)
  rw [← heq] at hresp
  have hlarge := hresp.eventually (Iio_mem_nhds (show L ^ alphaExp ε < 2 * L ^ alphaExp ε by linarith))
  have hl : responseInvMobility (criticalHeatBathZero ε) κ ≤ (4 * A / b ^ 2) * (criticalCost ε ⊤ s₀ r).toReal := by
    apply le_of_tendsto hmob
    filter_upwards [H.estimates r hr, cost_real_eventually H hr, hlarge] with q HQ hN hG
    let M := ObsModel.mk ε ⊤ q.1 q.2 s₀
    let V := condVar M r (zeroWave M.N)
    have hV : b * r ^ alphaExp ε ≤ V := by simpa only [hb, ObsModel.α] using zero_variance_lower HQ hε hr0
    have hV0 : 0 < V := (mul_pos hb0 ht).trans_le hV
    have h1 := HQ.response (zeroWave M.N) κ hκ
    rw [smooth_zero_wave, normSq_zero_wave, mul_one] at h1
    have h2 := h1 hV0
    have hpow : r ^ (2 * alphaExp ε) = (r ^ alphaExp ε) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hr0.le, Real.rpow_two]
    change V ^ 2 ≤ torusHeatBathResponse ε q.1 q.2 κ (zeroWave q.2) *
      (V + κ * (A * (M.cost r).toReal * r ^ (2 * alphaExp ε))) at h2
    rw [hpow] at h2
    have hG0 := (heatBathResponseSchur ε hε q.1 q.2 (neg_pos.1 (HQ.admissible.param.2 rfl)) κ (zeroWave q.2) hκ).1
    have hh := inverse_bound hV0 hG0 hκ hA ENNReal.toReal_nonneg hb0 ht hV (by linarith only [hG, hV, h4]) h2
    refine hh.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hN.2 (show 0 ≤ 2 * A / b ^ 2 by positivity)
    convert h3 using 1 <;> ring
  have hgr := cost_real_growth H hC hL hLr
  have heq : r / L = d := by dsimp [r]; field_simp [hL0.ne']
  rw [heq] at hgr
  exact hl.trans ((mul_le_mul_of_nonneg_left hgr (by positivity : 0 ≤ 4 * A / b ^ 2)).trans_eq (by ring))

end Phi44Eps.Proofs.HeatCost

namespace Phi44Eps.Proofs

open HeatCost

/-- The mobility bounds in the proof of Theorem A.1, paper line 9471. -/
theorem heatBathCostMobility : Phi44Eps.HeatBathCost.partMobility.Stmt := by
  obtain ⟨gb, hgb, r₀, C, hr₀, hC, H⟩ := common_inputs one_pos
  refine ⟨gb, hgb, r₀, fun s => max (4 * C s ^ 5) (128 * C s ^ 2), hr₀,
    fun s => lt_of_lt_of_le (by positivity [hC s]) (le_max_left _ _), ?_⟩
  intro Rs hRs
  obtain ⟨e, he, H⟩ := H Rs hRs
  refine ⟨e, he, fun ε he₀ he₁ s₀ hs => ?_⟩
  obtain ⟨hε, _, H⟩ := H ε he₀ he₁
  obtain ⟨B, _, H⟩ := H s₀ hs
  have hpos := zero_pos H (hC s₀) hε
  have hlim := length_atTop H (hC s₀) hε
  refine ⟨hpos, hlim, ?_⟩
  have hlarge := hlim.eventually (eventually_ge_atTop (2 * C s₀ * max (4 * s₀) (C s₀ * s₀)))
  filter_upwards [hlarge, self_mem_nhdsWithin] with κ hLκ hκ
  have hk : 0 < κ := hκ
  have hℓ : 4 * s₀ ≤ responseLength ε (criticalHeatBathZero ε) κ := by
    have h := le_max_left (4 * s₀) (C s₀ * s₀)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * C s₀ by positivity [hC s₀])
    have h'' := mul_le_mul_of_nonneg_right H.const_ge (show 0 ≤ 4 * s₀ by linarith [H.start])
    nlinarith only [hLκ, h', h'', H.start]
  have hlow := lower_mobility_at H (hC s₀) hε hk (hpos κ hk) hLκ
  have hup := upper_mobility_at H (hC s₀) (hC s₀) (b := 1 / 2) (d := 8) rfl (by norm_num) (by norm_num) (by norm_num) hε hpos hk hℓ
  have ha : 0 ≤ responseInvMobility (criticalHeatBathZero ε) κ := inv_nonneg.2 (mul_nonneg hk.le (hpos κ hk).le)
  constructor
  · rw [← ENNReal.ofReal_toReal (H.costFinite _ hℓ).ne]
    exact ENNReal.ofReal_le_ofReal (hlow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha))
  · rw [← ENNReal.ofReal_toReal (H.costFinite _ hℓ).ne, ← ENNReal.ofReal_mul (show 0 ≤ max (4 * C s₀ ^ 5) (128 * C s₀ ^ 2) by positivity [hC s₀])]
    have heq : 4 * C s₀ / (1 / 2 : ℝ) ^ 2 * (C s₀ * 8) = 128 * C s₀ ^ 2 := by ring
    rw [heq] at hup
    exact ENNReal.ofReal_le_ofReal (hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg))

end Phi44Eps.Proofs
