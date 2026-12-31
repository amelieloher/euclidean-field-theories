module

public import Phi44Eps.Statements.S18A.CostStatements
public import Phi44Eps.Proofs.S18A.Spins.Inputs
import Phi44Eps.Proofs.S15.Rate.Main
import Phi44Eps.Proofs.S15.Rate.Torus
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S15.Spectrum.Mobility
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Proposition 18.6, inverse mobility
Paper lines 7963–7976. The lower bound uses the uncut rate at half the
critical relaxation length. For the upper bound we observe at a fixed
multiple of the relaxation length and use (e.exist.resp).
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Matrix

namespace Phi44Eps.Proofs.SpinCost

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

section Dynamics

variable {ε : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field}

theorem mobility_facts (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤)
    (hφ : IsCriticalDynamics ε g W φ P) {κ : ℝ} (hκ : 0 < κ) :
    0 < invMobility φ P κ ∧ 0 < relaxLength ε φ P κ ∧
    invMobility φ P κ = (κ * relaxLength ε φ P κ ^ alphaExp ε)⁻¹ := by
  obtain ⟨h, hd, hl⟩ := mobilityOfResponse ε hε g hg hg' Ω P W φ hφ κ hκ
  have ha : 0 < invMobility φ P κ := inv_pos.mpr h.pos
  refine ⟨ha, Real.rpow_pos_of_pos (mul_pos hκ ha) _, ?_⟩
  rw [hl, ← hd, invMobility]

theorem lower_mobility_at {C s₀ A B : ℝ} (H : Inputs C ε g s₀ A B) (hC : 0 < C)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤)
    (hφ : IsCriticalDynamics ε g W φ P) {κ : ℝ} (hκ : 0 < κ)
    (hL : 2 * max (4 * s₀) (C * s₀) ≤ relaxLength ε φ P κ) :
    (criticalCost ε g s₀ (relaxLength ε φ P κ)).toReal ≤ 4 * C ^ 2 * invMobility φ P κ := by
  let L := relaxLength ε φ P κ
  have hL0 : 0 < L := (mobility_facts hε hg hg' hφ hκ).2.1
  have ha := (mobility_facts hε hg hg' hφ hκ).1
  have hR : 4 * s₀ ≤ L / 2 := by
    have := le_max_left (4 * s₀) (C * s₀)
    linarith only [hL, this]
  have hRu : C * s₀ ≤ L / 2 := by
    have := le_max_right (4 * s₀) (C * s₀)
    linarith only [hL, this]
  have hl := lower_at hε hg hg' hC hκ hφ (show L / 2 < L by linarith) (H.uncut _ hRu)
  have hl' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  rw [ENNReal.toReal_ofReal (by positivity)] at hl'
  have hgrowth := cost_real_growth H hC hR (show L / 2 ≤ L by linarith)
  have hratio : L / (L / 2) = 2 := by field_simp [hL0.ne']
  rw [hratio] at hgrowth
  exact hgrowth.trans ((mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ C * 2)).trans_eq (by ring))

end Dynamics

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

theorem zero_variance_lower {M : ObsModel} {r A B : ℝ} (H : TorusEstimates M r A B)
    (hε : M.ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hr : 0 < r) :
    (Real.Gamma (1 - M.α / 2) / 2) * r ^ M.α ≤ condVar M r (zeroWave M.N) := by
  have hα := (alpha_range hε).2
  have hG : 0 < Real.Gamma (1 - M.α / 2) := Real.Gamma_pos_of_pos (by dsimp [ObsModel.α]; linarith)
  have hp : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
  have e : cutMass M.ε r = (r ^ M.α * Real.Gamma (1 - M.α / 2))⁻¹ := by
    rw [ObsModel.α, cutMass, Real.rpow_neg hr.le, div_eq_mul_inv, mul_inv]
  have h := H.zeroVar
  rw [e, mul_comm, ← div_eq_mul_inv] at h
  have hh := (le_div_iff₀ (mul_pos hp hG)).1 h
  linarith only [hh]

theorem upper_mobility_at {ε : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field}
    {C s₀ A B b d : ℝ} (H : Inputs C ε g s₀ A B) (hC : 0 < C) (hA : 0 < A)
    (hb : b = Real.Gamma (1 - alphaExp ε / 2) / 2) (hb0 : 0 < b) (hd : 1 ≤ d) (hd' : 4 / b ≤ d)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤)
    (hφ : IsCriticalDynamics ε g W φ P) {κ : ℝ} (hκ : 0 < κ)
    (hL : 4 * s₀ ≤ relaxLength ε φ P κ) :
    invMobility φ P κ ≤ (4 * A / b ^ 2 * (C * d)) *
      (criticalCost ε g s₀ (relaxLength ε φ P κ)).toReal := by
  let L := relaxLength ε φ P κ
  let r := d * L
  have hL0 : 0 < L := (mobility_facts hε hg hg' hφ hκ).2.1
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
  obtain ⟨hresp, _, hmob, _⟩ := responseLimits ε hε g hg hg' Ω P W φ hφ κ hκ
  rw [← (mobilityOfResponse ε hε g hg hg' Ω P W φ hφ κ hκ).2.2] at hresp
  have hlarge := hresp.eventually (Iio_mem_nhds (show L ^ alphaExp ε < 2 * L ^ alphaExp ε by linarith))
  have hl : invMobility φ P κ ≤ (4 * A / b ^ 2) * (criticalCost ε g s₀ r).toReal := by
    apply le_of_tendsto hmob
    filter_upwards [H.estimates r hr, cost_real_eventually H hr, hlarge] with q HQ hN hG
    let M := ObsModel.mk ε g q.1 q.2 s₀
    let V := condVar M r (zeroWave M.N)
    have hV : b * r ^ alphaExp ε ≤ V := by simpa only [hb, ObsModel.α] using zero_variance_lower HQ hε hr0
    have hV0 : 0 < V := (mul_pos hb0 ht).trans_le hV
    have h1 := HQ.response (zeroWave M.N) κ hκ
    rw [smooth_zero_wave, normSq_zero_wave, mul_one] at h1
    have h2 := h1 hV0
    have hpow : r ^ (2 * alphaExp ε) = (r ^ alphaExp ε) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hr0.le, Real.rpow_two]
    change V ^ 2 ≤ torusSpinResponse ε g q.1 q.2 κ (zeroWave q.2) *
      (V + κ * (A * (M.cost r).toReal * r ^ (2 * alphaExp ε))) at h2
    rw [hpow] at h2
    have hG0 := Phi44Eps.Proofs.RateDependence.torusSpinResponse_nonneg hε hg hg' q.1 (zeroWave q.2) hκ
    have hh := inverse_bound hV0 hG0 hκ hA ENNReal.toReal_nonneg hb0 ht hV (by linarith only [hG, hV, h4]) h2
    change responseInvMobility _ κ ≤ _
    rw [responseInvMobility]
    refine hh.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hN.2 (show 0 ≤ 2 * A / b ^ 2 by positivity)
    convert h3 using 1 <;> ring
  have hgr := cost_real_growth H hC hL hLr
  have heq : r / L = d := by dsimp [r]; field_simp [hL0.ne']
  rw [heq] at hgr
  exact hl.trans ((mul_le_mul_of_nonneg_left hgr (by positivity : 0 ≤ 4 * A / b ^ 2)).trans_eq (by ring))

end Phi44Eps.Proofs.SpinCost

namespace Phi44Eps.Proofs

open SpinCost

/-- Proposition 18.6, the bounds on the inverse mobility. -/
theorem spinDynamicsCostMobility_of (h1 : Phi44Eps.UncutRate.Stmt) (h2 : Phi44Eps.CriticalCostComparison.Stmt) :
    Phi44Eps.SpinDynamicsCost.partMobility.Stmt := by
  obtain ⟨cap, hcap, hrate⟩ := responseRateDependenceCritical
  obtain ⟨gb, hgb, r₀, C, hr₀, hC, H⟩ := common_inputs h1 h2 hcap
  refine ⟨gb, hgb, r₀, fun s => 4 * C s ^ 2, hr₀, fun s => mul_pos (by norm_num) (sq_pos_of_pos (hC s)), ?_⟩
  intro Rs hRs
  obtain ⟨e, he, H⟩ := H Rs hRs
  refine ⟨e, he, fun ε he₀ he₁ g s₀ hg hg' hs => ?_⟩
  obtain ⟨hε, hecap, H⟩ := H ε he₀ he₁
  obtain ⟨A, B, hA, _, H⟩ := H g s₀ hg hg' hs
  let b := Real.Gamma (1 - alphaExp ε / 2) / 2
  have hb : 0 < b := div_pos (Real.Gamma_pos_of_pos (by linarith [(alpha_range hε).2])) (by norm_num)
  let d := max 1 (4 / b)
  have hd : 1 ≤ d := le_max_left _ _
  have hd0 : 0 < d := one_pos.trans_le hd
  let Cg := 4 * A / b ^ 2 * (C s₀ * d)
  have hCg : 0 < Cg := mul_pos (div_pos (mul_pos (by norm_num) hA) (sq_pos_of_pos hb)) (mul_pos (hC s₀) hd0)
  refine ⟨Cg, hCg, fun Ω _ P _ W φ hφ => ?_⟩
  obtain ⟨_, _, _, _, hL⟩ := hrate ε he₀ hecap g hg hg' Ω P W φ hφ
  have hlarge := hL.eventually (eventually_ge_atTop (2 * max (4 * s₀) (C s₀ * s₀)))
  filter_upwards [hlarge, self_mem_nhdsWithin] with κ hLκ hκ
  have hk : 0 < κ := hκ
  have hℓ : 4 * s₀ ≤ relaxLength ε φ P κ := by
    have h := le_max_left (4 * s₀) (C s₀ * s₀)
    have hs0 := H.start
    linarith only [hLκ, h, hs0]
  have hlow := lower_mobility_at H (hC s₀) hε hg hg' hφ hk hLκ
  have hup := upper_mobility_at H (hC s₀) hA rfl hb hd (le_max_right _ _) hε hg hg' hφ hk hℓ
  constructor
  · rw [← ENNReal.ofReal_toReal (H.costFinite _ hℓ).ne]
    exact ENNReal.ofReal_le_ofReal hlow
  · rw [← ENNReal.ofReal_toReal (H.costFinite _ hℓ).ne, ← ENNReal.ofReal_mul hCg.le]
    exact ENNReal.ofReal_le_ofReal hup

end Phi44Eps.Proofs
