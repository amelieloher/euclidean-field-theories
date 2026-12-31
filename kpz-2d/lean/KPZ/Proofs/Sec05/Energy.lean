module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Energy
public import KPZ.Statements.Sec05.Stopped
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Energy.Admissible
import KPZ.Proofs.Sec05.Energy.Bootstrap
import KPZ.Proofs.Sec05.Energy.FlowGood
import KPZ.Proofs.Sec05.Energy.Tails
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Proposition 5.10, energy of the maximiser

The tail at time one closes by running the flow for time `A₀/K`.
The excess comparison then gives the moments at all admissible times.
Source: Proposition 5.10.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ

open Energy

private theorem lp_mul_bound {f : Height → ℝ} {μ : Measure Height} {p c B : ℝ} (hc : 0 ≤ c)
    (hB : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun h => c * f h) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (c * B) := by
  calc
    _ ≤ ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) μ := by
      change eLpNorm (c • f) (ENNReal.ofReal p) μ ≤ _
      simpa only [Real.enorm_eq_ofReal hc] using
        (eLpNorm_const_smul_le' (p := ENNReal.ofReal p) (μ := μ) (f := f) (c := c))
    _ ≤ _ := (mul_le_mul_of_nonneg_left hB bot_le).trans_eq (ENNReal.ofReal_mul hc).symm

/-- Energy of the maximiser from the designated-pair estimate and the stopped flow. -/
public theorem maximiserEnergy_of (h1 : KPZ.DesignatedPairs.Stmt) (h2 : KPZ.StoppedEnergy.Stmt)
    (h3 : KPZ.Foundations.StationaryKernel.Stmt) (h4 : KPZ.Foundations.StationaryInvariance.Stmt) :
    KPZ.MaximiserEnergy.Stmt := by
  intro η p hp
  let α := p + 1
  have hα : 1 < α := by dsimp [α]; linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (α + 2)
  have hqα : α < (q : ℝ) := by linarith only [hq]
  have hq₁ : 1 ≤ q := by
    exact_mod_cast (show (1 : ℝ) ≤ q by linarith only [hqα, hα])
  obtain ⟨uD, CD, huD, hD⟩ := h1 η α hα.le q hq
  obtain ⟨v₁, hv₁, hid⟩ := Kernel.exists_coupling_identity η
  let n : ℝ := ((q * 2 : ℕ) : ℝ)
  let b := 1 / (n * (n + 1))
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (show 0 < q * 2 by omega)
  have hb : 0 < b := one_div_pos.mpr (mul_pos hn (by linarith))
  let Cbad := timeExcessConstant α * (b / 2) ^ (-α)
  let Ctime := timeExcessConstant α * 2 ^ α
  let Cgood := 2 * max CD 1 * Ctime
  let B := max 1 (η.autocorr 0)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hCbad : 0 < Cbad :=
    mul_pos (timeExcessConstant_pos hα) (Real.rpow_pos_of_pos (by positivity) _)
  have hCtime : 0 < Ctime :=
    mul_pos (timeExcessConstant_pos hα) (Real.rpow_pos_of_pos (by norm_num) _)
  have hCgood : 0 ≤ Cgood :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_right _ _))) hCtime.le
  obtain ⟨A, hA, hBA, hgood⟩ := choose_large_time_factor (C := Cgood) (B := B) hqα
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨U, hU, hbad⟩ := choose_small_coupling (zero_lt_one.trans hα) hCbad hA₀
  let u₀ := min uD (min v₁ U)
  let M₀ := A ^ α
  let C := (1 + p * (Ctime * M₀)) ^ p⁻¹
  have hM₀ : 0 ≤ M₀ := Real.rpow_nonneg hA₀.le _
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  refine ⟨u₀, C, lt_min huD (lt_min hv₁ hU), ?_⟩
  intro d v hw l hl hlt μ hμ s hs
  let _ : IsProbabilityMeasure μ := hμ.1
  let u := referenceCoupling η d v
  let Γ := gammaFactor η d v
  let X := normalizedDensity η d v l
  have hl₀ := zero_lt_one.trans_le hl
  have hu : 0 < u := hw.coupling_pos
  have huU : u ≤ U := hw.coupling_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hv : v ≤ v₁ := (Kernel.strength_le hw).trans
    (hw.coupling_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hstrength : v * Γ d ≤ u := strength_gamma_le hw
    (fun he he₁ heP => hid hw.v_pos hv he he₁ heP)
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  have hwD : WeakCoupling η uD d v :=
    { hw with coupling_le := hw.coupling_le.trans (min_le_left _ _) }
  obtain ⟨Ω, mΩ, P, ξ₀, hP, hξ₀⟩ := Foundations.whiteNoiseExists l hl₀
  let _ := mΩ
  let _ := hP
  obtain ⟨ξ, hξ, _⟩ := Foundations.regularVersion l Ω P ξ₀ hξ₀
  have hΓ (r : ℝ) (hr : r ≤ 1) : 0 < Γ r :=
    zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hr)
  have hXbound (r : ℝ) (hr : r ∈ Icc d 1) :
      ∀ᵐ h ∂μ, X 1 r h ≤ B / r ^ 2 := by
    filter_upwards [hμ.2.1] with h hh
    let m := maximiser 1 h 0
    let _ : IsProbabilityMeasure m := probability_maximiser hl₀ hlt one_pos hh.1 0
    have hr₀ := hw.d_pos.trans_le hr.1
    have hrl : ENNReal.ofReal r ≤ l := (ENNReal.ofReal_le_one.mpr hr.2).trans hl
    have hpair := pairDensity_le η hr₀ hl₀ hrl m
    calc
      _ ≤ pairDensity η l r m := (div_le_iff₀ (hΓ r hr.2)).2
        (le_mul_of_one_le_right (pairDensity_nonneg η r l m) (KPZ.one_le_gammaFactor hw hr.2))
      _ ≤ r⁻¹ ^ 2 * B := hpair.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
      _ = _ := by rw [inv_pow, div_eq_mul_inv, mul_comm]
  have htail₁ : ∀ r ∈ Icc d 1, ∀ K > 0, μ {h | K < X 1 r h} ≤ ENNReal.ofReal (M₀ / K ^ α) := by
    apply close_tail_envelope (I := Icc d 1) (nonempty_Icc.mpr hw.d_le_one)
      (X 1) (zero_lt_one.trans hα) hA
    · refine ⟨B / d ^ 2, by positivity [hw.d_pos], fun r hr => ?_⟩
      exact (hXbound r hr).mono fun h hh => hh.trans
        (div_le_div_of_nonneg_left hB.le (sq_pos_of_pos hw.d_pos)
          (pow_le_pow_left₀ hw.d_pos.le hr.1 2))
    · intro M hM ht r hr K hKA
      have hK := hA₀.trans_le hKA
      have hr₀ := hw.d_pos.trans_le hr.1
      by_cases hlarge : B / r ^ 2 ≤ K
      · have hz : μ {h | K < X 1 r h} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          exact (hXbound r hr).mono fun h hh => not_lt.mpr (hh.trans hlarge)
        simp only [measureReal_def, hz, ENNReal.toReal_zero, mul_zero]
        positivity
      have hKr : K * r ^ 2 ≤ A :=
        ((lt_div_iff₀ (sq_pos_of_pos hr₀)).mp (lt_of_not_ge hlarge)).le.trans hBA
      let T := A / K
      let scale := Real.sqrt T
      have hT : 0 < T := div_pos hA₀ hK
      have hT₁ : T ≤ 1 := (div_le_one₀ hK).mpr hKA
      have hrscale : r ≤ scale := (Real.le_sqrt hr₀.le hT.le).mpr
        ((le_div_iff₀ hK).mpr (by simpa only [mul_comm] using hKr))
      have hscale₁ : scale ≤ 1 := Real.sqrt_le_one.mpr hT₁
      have hAT : K * T = A := mul_div_cancel₀ _ hK.ne'
      have hTadm : IsAdmissibleTime l (1 + T) := ⟨by linarith, Or.inl (by linarith)⟩
      have ht' (r' k : ℝ) (hrd : d ≤ r') (hr₁ : r' ≤ 1) (hk : 0 < k) :
          μ {h | k * Γ r' < pairDensity η l r' (maximiser (1 + T) h 0)} ≤
            ENNReal.ofReal (Ctime * M / k ^ α) := by
        have h := admissible_tail h4 hw hl hlt hμ hrd hr₁ hTadm hα
          (zero_le_one.trans hM) hk (ht r' ⟨hrd, hr₁⟩)
        have he : {h | k < X (1 + T) r' h} =
            {h : Height | k * Γ r' < pairDensity η l r' (maximiser (1 + T) h 0)} := by
          ext h
          exact lt_div_iff₀ (hΓ r' hr₁)
        rw [← he]
        exact h
      have hdesign := hD d v hwD l hl hlt T r hT₁ hr.1 hrscale Height μ
        (fun h => maximiser (1 + T) h 0) (measurable_maximiser_fixed _)
        (hμ.2.1.mono fun h hh => probability_maximiser hl₀ hlt
          (zero_lt_one.trans_le hTadm.1) hh.1 0)
        (Ctime * M) ht'
      have hstop := stationary_bad_probability h3 h4 hw hl hlt hμ hξ hT hT₁ hb hα
        (zero_le_one.trans hM) hstrength (ht d ⟨le_rfl, hw.d_le_one⟩)
      have hfinal := stopped_tail h2 h3 hw.d_pos hw.v_pos.le hdl hlt hμ hξ hT hr₀
        ((ENNReal.ofReal_le_one.mpr hr.2).trans hl)
        (mul_nonneg hK.le (hΓ r hr.2).le) hq₁
      let E := μ {h | K < X 1 r h}
      have he : E = μ {h | K * Γ r < pairDensity η l r (maximiser 1 h 0)} := by
        have H : {h | K < X 1 r h} =
            {h : Height | K * Γ r < pairDensity η l r (maximiser 1 h 0)} := by
          ext h
          exact lt_div_iff₀ (hΓ r hr.2)
        exact congrArg μ H
      have hW : 0 < T * Γ scale := mul_pos hT (hΓ scale hscale₁)
      have heq : Cbad * M * (u * T) ^ α =
          timeExcessConstant α * (b / 2) ^ (-α) * M * (u * T) ^ α := rfl
      have hg :
          ENNReal.ofReal ((K * Γ r) ^ q) * E ≤
            ENNReal.ofReal ((K * Γ r) ^ q) * ENNReal.ofReal (Cbad * M * (u * T) ^ α) +
              ENNReal.ofReal (Cgood * (Γ r / (T * Γ scale)) ^ q * M * (T * Γ scale) ^ α) := by
        rw [he, heq]
        refine hfinal.trans (add_le_add (mul_le_mul_of_nonneg_left hstop bot_le) ?_)
        refine (mul_le_mul_of_nonneg_left hdesign bot_le).trans ?_
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply ENNReal.ofReal_le_ofReal
        change 2 * (CD * (Γ r / (T * Γ scale)) ^ q * (Ctime * M) * (T * Γ scale) ^ α) ≤ _
        rw [show 2 * (CD * (Γ r / (T * Γ scale)) ^ q * (Ctime * M) * (T * Γ scale) ^ α) =
          (2 * CD * Ctime) * (Γ r / (T * Γ scale)) ^ q * M * (T * Γ scale) ^ α by ring]
        have hCD : 2 * CD * Ctime ≤ Cgood :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
            hCtime.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD
            (pow_nonneg (div_nonneg (hΓ r hr.2).le hW.le) _)) (zero_le_one.trans hM))
          (Real.rpow_nonneg hW.le _)
      have hscaled := scaled_tail_arithmetic (q := q) (μtail := E) prob_le_one hqα hK
        (hΓ r hr.2) hT (KPZ.one_le_gammaFactor hw hscale₁) hA hAT hu (zero_le_one.trans hM)
        hCbad.le hCgood hg
      exact hscaled.trans (by
        have h := hbad u ⟨hu, huU⟩
        nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h hgood) (zero_le_one.trans hM)])
  have hLp (r : ℝ) (hr : r ∈ Icc d 1) :
      eLpNorm (X s r) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
    have h0 (h : Height) : 0 ≤ X s r h :=
      div_nonneg (pairDensity_nonneg η r l _) (hΓ r hr.2).le
    exact lp_of_tail (measurable_normalizedDensity η d v hl₀ s (hw.d_pos.trans_le hr.1))
      h0 hp (mul_nonneg hCtime.le hM₀) (fun K hK =>
        admissible_tail h4 hw hl hlt hμ hr.1 hr.2 hs hα hM₀ hK (htail₁ r hr))
  have hpairLp (r : ℝ) (hr : r ∈ Icc d 1) :
      eLpNorm (fun h : Height => pairDensity η l r (maximiser s h 0))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Γ r) := by
    have H := lp_mul_bound (hΓ r hr.2).le (hLp r hr)
    have he : (fun h => Γ r * X s r h) = fun h : Height => pairDensity η l r (maximiser s h 0) := by
      funext h
      exact mul_div_cancel₀ _ (hΓ r hr.2).ne'
    rw [he, mul_comm (Γ r) C] at H
    exact H
  refine ⟨fun r hdr hr₁ => hpairLp r ⟨hdr, hr₁⟩, ?_⟩
  have H := lp_mul_bound hw.v_pos.le (hpairLp d ⟨le_rfl, hw.d_le_one⟩)
  simp only [pairing_eq_strength_mul]
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc, mul_comm v C, mul_assoc]
  exact mul_le_mul_of_nonneg_left hstrength hC

end KPZ
