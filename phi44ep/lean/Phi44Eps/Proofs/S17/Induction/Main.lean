module

public import Phi44Eps.Statements.S17.Induction
public import Phi44Eps.Statements.S17.LowerJunction
import Phi44Eps.Proofs.S17.Induction.Rates
import Phi44Eps.Proofs.S17.Induction.Settings
import Phi44Eps.Proofs.S17.Induction.Numbers
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Slopes.Bijection

/-! Theorem 17.9, paper lines 7483–7529: induction over lengths. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Induction

private theorem main_bound {M : ObsModel} (hM : M.IsAdmissible) {J : JunctionConstants} {D U Rmax : ℝ}
    (hD : 2 ≤ D) (hU : 0 < U) (hk : 3 ≤ J.k)
    (hΛ : 4 * D ≤ J.Λ) (hΛg : D * D * (D * Real.exp 1) ≤ J.Λ)
    (hΛu : (D * Real.exp 1) * U * (1 + D * Real.exp 1) ≤ J.Λ)
    (hstar : J.Λ ^ (10 * J.k) ≤ J.Cstar)
    (hstart : M.cost (4 * M.s₀) ≤ .ofReal D)
    (hg : ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax →
      M.cost R ≤ .ofReal (D * (R / r) ^ (D * J.gbar)) * M.cost r ∧ M.cost r < ⊤)
    (hs : ∀ r T l : ℝ, 4 * M.s₀ ≤ r → r ≤ T → T ≤ Rmax → 0 < l → D * l ≤ r →
      0 < M.rateAt (.ofReal T) l ∧ M.length (.ofReal T) (M.rateAt (.ofReal T) l) = l ∧
      .ofReal (M.invMobAt (.ofReal T) l) ≤ .ofReal D * M.cost r)
    (hu : ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T (κ / 2) →
      let R := J.Λ ^ J.k * M.length (.ofReal T) κ
      M.cost R ≤ .ofReal U * (.ofReal (J.Λ ^ (M.α * J.k) * M.invMob (.ofReal T) κ) + .ofReal J.Λ⁻¹ * ⨆ s ∈ Icc (4 * M.s₀) R, M.cost s))
    {T : ℝ} (hT : 4 * M.s₀ ≤ T) (hTm : T ≤ Rmax) :
    ∀ r, 4 * M.s₀ ≤ r → r ≤ T →
      M.IsLength (.ofReal T) (r / J.Λ) ∧ M.cost r ≤ .ofReal (J.Cstar * M.invMobAt (.ofReal T) (r / J.Λ)) := by
  let H := J.Λ ^ (J.k + 1)
  let δ := J.slope
  let β := D * J.gbar
  let G := D * Real.exp 1
  let P := J.Λ ^ J.k
  let B := 4 * M.s₀
  let Rtop := ENNReal.ofReal T
  let A := M.invMobAt Rtop
  let N := fun r => (M.cost r).toReal
  let L := Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw Rtop 0] ^ (1 / M.α))
  have hD₀ : 0 < D := by linarith
  have hΛ₀ : 0 < J.Λ := by linarith
  have hΛ₁ : 1 ≤ J.Λ := by linarith
  have hDΛ : D ≤ J.Λ := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hΛ₀ _
  have hP₁ : 1 ≤ P := Real.one_le_rpow hΛ₁ (by linarith)
  have hPH : P * J.Λ = H := by
    change J.Λ ^ J.k * J.Λ = J.Λ ^ (J.k + 1)
    rw [Real.rpow_add hΛ₀, Real.rpow_one]
  obtain ⟨hH, hδ, heq, hβ, hsmall, hβδ⟩ := window_numbers hD hk hΛ
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ : 0 < H := by linarith
  have hG : D ≤ G := by
    change D ≤ D * Real.exp 1
    exact le_mul_of_one_le_right hD₀.le (Real.one_le_exp (by norm_num))
  have hG₀ : 0 < G := hD₀.trans_le hG
  have hG₁ : 1 ≤ G := by linarith
  have hC : J.Λ ≤ J.Cstar := by
    calc J.Λ = J.Λ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ J.Λ ^ (10 * J.k) := Real.rpow_le_rpow_of_exponent_le hΛ₁ (by linarith)
      _ ≤ J.Cstar := hstar
  have hC₀ : 0 < J.Cstar := hΛ₀.trans_le hC
  have hC₁ : D * G ≤ J.Cstar := by
    apply le_trans _ (hΛg.trans hC)
    change D * G ≤ D * D * G
    nlinarith only [mul_nonneg (show 0 ≤ D - 1 by linarith) (mul_nonneg hD₀.le hG₀.le)]
  have hC₂ : D * G * D ≤ J.Cstar := by
    change D * D * G ≤ J.Λ at hΛg
    nlinarith only [hΛg.trans hC]
  have hB : 0 < B := by dsimp [B]; linarith [hM.s₀_pos]
  have hRtop : ENNReal.ofReal (4 * M.s₀) ≤ Rtop := ENNReal.ofReal_le_ofReal hT
  obtain ⟨hb, hanti, hinv, hrate, hmono, hone, hcont⟩ := lengthBijection M hM Rtop hRtop
  have valid (s : ℝ) (hₛ : 0 < s) (hDs : D * s ≤ T) : s ∈ L := by
    obtain ⟨hκ, hl, _⟩ := hs T T s hT le_rfl hTm hₛ hDs
    exact hl ▸ hb.mapsTo (show M.rateAt Rtop s ∈ Ioi 0 from hκ)
  have apos (s : ℝ) (hₛ : 0 < s) (hDs : D * s ≤ T) : 1 ≤ A s := hone s (valid s hₛ hDs)
  have amono {s t : ℝ} (hₛ : 0 < s) (hst : s ≤ t) (hDt : D * t ≤ T) : A s ≤ A t :=
    hmono (valid s hₛ ((mul_le_mul_of_nonneg_left hst hD₀.le).trans hDt))
      (valid t (hₛ.trans_le hst) hDt) hst
  have nnonneg (r : ℝ) : 0 ≤ N r := ENNReal.toReal_nonneg
  have nfinite (r : ℝ) (hr : B ≤ r) (hrT : r ≤ T) : M.cost r ≠ ⊤ := ((hg r r hr le_rfl (hrT.trans hTm)).2).ne
  have nreal (r : ℝ) (hr : B ≤ r) (hrT : r ≤ T) : ENNReal.ofReal (N r) = M.cost r := ENNReal.ofReal_toReal (nfinite r hr hrT)
  have ngrow (r R : ℝ) (hr : B ≤ r) (hrR : r ≤ R) (hRT : R ≤ T) : N R ≤ D * (R / r) ^ β * N r := by
    have hpos : 0 ≤ D * (R / r) ^ β := mul_nonneg hD₀.le (Real.rpow_nonneg (div_nonneg (hB.le.trans (hr.trans hrR)) (hB.le.trans hr)) _)
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (nfinite r hr (hrR.trans hRT))) (hg r R hr hrR (hRT.trans hTm)).1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at he
  have ngrow_short (r R : ℝ) (hr : B ≤ r) (hrR : r ≤ R) (hRT : R ≤ T) (hw : R / r ≤ Real.exp (4 * H)) : N R ≤ G * N r :=
    (ngrow r R hr hrR hRT).trans (mul_le_mul_of_nonneg_right (growth_factor hD₀.le hβ hsmall (div_pos (hB.trans_le (hr.trans hrR)) (hB.trans_le hr)) hw) (nnonneg r))
  have static_real (r s : ℝ) (hr : B ≤ r) (hrT : r ≤ T) (hₛ : 0 < s) (hDs : D * s ≤ r) : A s ≤ D * N r := by
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (nfinite r hr hrT)) (hs r T s hr hrT hTm hₛ hDs).2.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD₀.le, ENNReal.toReal_ofReal (by linarith [apos s hₛ (hDs.trans hrT)] : 0 ≤ A s)] at he
  have domain (r : ℝ) (hr : B ≤ r) (hrT : r ≤ T) : D * (r / J.Λ) ≤ T := by
    have h : D * (r / J.Λ) ≤ J.Λ * (r / J.Λ) := mul_le_mul_of_nonneg_right hDΛ (div_nonneg (hB.le.trans hr) hΛ₀.le)
    rw [mul_div_cancel₀ _ hΛ₀.ne'] at h
    exact h.trans hrT
  have hbase (r : ℝ) (hr : B ≤ r) (hrT : r ≤ T) (hshort : r ≤ B * Real.exp (4 * H)) : N r ≤ J.Cstar * A (r / J.Λ) := by
    have hN : N B ≤ D := by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hstart
      rwa [ENNReal.toReal_ofReal hD₀.le] at he
    have hA := apos _ (div_pos (hB.trans_le hr) hΛ₀) (domain r hr hrT)
    calc N r ≤ G * N B := ngrow_short B r le_rfl hr hrT ((div_le_iff₀ hB).2 (by simpa [mul_comm] using hshort))
      _ ≤ G * D := mul_le_mul_of_nonneg_left hN hG₀.le
      _ ≤ J.Cstar := by simpa [mul_comm] using hC₁
      _ ≤ J.Cstar * A (r / J.Λ) := le_mul_of_one_le_right hC₀.le hA
  have hstep (R : ℝ) (hR : B ≤ R) (hRT : R ≤ T) (hbig : B * Real.exp (4 * H) < R)
      (IH : ∀ s, B ≤ s → s ≤ R / J.Λ → N s ≤ J.Cstar * A (s / J.Λ)) : N R ≤ J.Cstar * A (R / J.Λ) := by
    let r₀ := R / H
    have hR₀ : 0 < R := hB.trans_le hR
    have hr₀ : 0 < r₀ := div_pos hR₀ hH₀
    have hΛH : J.Λ ≤ H := by linarith
    have hr₀R : r₀ ≤ R / J.Λ := div_le_div_of_nonneg_left hR₀.le hΛ₀ hΛH
    have hDr₀ : D * r₀ ≤ T := (mul_le_mul_of_nonneg_left hr₀R hD₀.le).trans (domain R hR hRT)
    have hD₁ : 1 ≤ D := by linarith
    have hr₀T : r₀ ≤ T := (le_mul_of_one_le_left hr₀.le hD₁).trans hDr₀
    have hHex : H ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
    have hHex4 : H ≤ Real.exp (4 * H) := hHex.trans (Real.exp_le_exp.mpr (by linarith))
    have hBr₀ : B ≤ r₀ := (le_div_iff₀ hH₀).2 ((mul_le_mul_of_nonneg_left hHex4 hB.le).trans hbig.le)
    have haI : Icc B r₀ ⊆ L := fun s h => valid s (hB.trans_le h.1) ((mul_le_mul_of_nonneg_left h.2 hD₀.le).trans hDr₀)
    let f := fun s => Real.log (A s) - δ * Real.log s
    have hcontf : ContinuousOn f (Icc B r₀) := (hcont.mono haI |>.log fun s h => (show 0 < A s from zero_lt_one.trans_le (hone s (haI h))).ne').sub
      (continuousOn_const.mul (continuousOn_id.log fun s h => (hB.trans_le h.1).ne'))
    obtain ⟨r₁, hr₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hBr₀) hcontf
    have hr₁₀ : 0 < r₁ := hB.trans_le hr₁.1
    have hDr₁ : D * r₁ ≤ T := (mul_le_mul_of_nonneg_left hr₁.2 hD₀.le).trans hDr₀
    have hA₀ : 0 < A r₀ := zero_lt_one.trans_le (apos _ hr₀ hDr₀)
    have hA₁ : 0 < A r₁ := zero_lt_one.trans_le (apos _ hr₁₀ hDr₁)
    have iht (s : ℝ) (hsB : B ≤ s) (hsR : s ≤ R / J.Λ) : N s ≤ J.Cstar * A s := by
      have hs₀ := hB.trans_le hsB
      have hsD := (mul_le_mul_of_nonneg_left hsR hD₀.le).trans (domain R hR hRT)
      exact (IH s hsB hsR).trans (mul_le_mul_of_nonneg_left (amono (div_pos hs₀ hΛ₀) (div_le_self hs₀.le hΛ₁) hsD) hC₀.le)
    have hAr₀ : A r₀ ≤ D * G * N r₀ := by
      have hgrow := ngrow_short r₀ (D * r₀) hBr₀ (le_mul_of_one_le_left hr₀.le hD₁) hDr₀ (by rw [mul_div_cancel_right₀ _ hr₀.ne']; exact hDΛ.trans (hΛH.trans hHex4))
      calc A r₀ ≤ D * N (D * r₀) := static_real _ _ (hBr₀.trans (le_mul_of_one_le_left hr₀.le hD₁)) hDr₀ hr₀ le_rfl
        _ ≤ D * (G * N r₀) := mul_le_mul_of_nonneg_left hgrow hD₀.le
        _ = D * G * N r₀ := by ring
    have hmin₀ : f r₁ ≤ f r₀ := hmin ⟨hBr₀, le_rfl⟩
    let x := r₀ / r₁
    have hx : 0 < x := div_pos hr₀ hr₁₀
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg ((one_le_div hr₁₀).2 hr₁.2)
    have hexp : D * G * D * J.Cstar ≤ Real.exp J.Λ := by
      calc D * G * D * J.Cstar ≤ J.Cstar * J.Cstar := mul_le_mul_of_nonneg_right hC₂ hC₀.le
        _ = Real.exp J.Λ := by rw [JunctionConstants.Cstar, ← Real.exp_add]; congr 1; ring
    have hcomp : A r₀ ≤ Real.exp J.Λ * x ^ β * A r₁ := by
      calc A r₀ ≤ D * G * N r₀ := hAr₀
        _ ≤ D * G * (D * x ^ β * N r₁) := mul_le_mul_of_nonneg_left (ngrow r₁ r₀ hr₁.1 hr₁.2 hr₀T) (mul_nonneg hD₀.le hG₀.le)
        _ ≤ D * G * (D * x ^ β * (J.Cstar * A r₁)) := by
          gcongr
          exact iht r₁ hr₁.1 (hr₁.2.trans hr₀R)
        _ = (D * G * D * J.Cstar) * x ^ β * A r₁ := by ring
        _ ≤ Real.exp J.Λ * x ^ β * A r₁ := by gcongr
    have hlogcomp : Real.log (A r₀) ≤ J.Λ + Real.log x * β + Real.log (A r₁) := by
      apply (Real.log_le_iff_le_exp hA₀).2
      rw [Real.exp_add, Real.exp_add, Real.exp_log hA₁, ← Real.rpow_def_of_pos hx]
      exact hcomp
    have hminlog : δ * Real.log x ≤ Real.log (A r₀) - Real.log (A r₁) := by
      change Real.log (A r₁) - δ * Real.log r₁ ≤ Real.log (A r₀) - δ * Real.log r₀ at hmin₀
      rw [show x = r₀ / r₁ from rfl, Real.log_div hr₀.ne' hr₁₀.ne']
      linarith only [hmin₀]
    have hlogβ := mul_le_mul_of_nonneg_right hβδ hlogx
    have hlogδ : δ * Real.log x ≤ 2 * J.Λ := by nlinarith only [hminlog, hlogcomp, hlogβ]
    have hlog : Real.log x ≤ 2 * H := by
      apply le_of_mul_le_mul_left _ hδ
      calc δ * Real.log x ≤ 2 * J.Λ := hlogδ
        _ = δ * (2 * H) := by rw [← heq]; ring
    have hx' := (Real.log_le_iff_le_exp hx).1 hlog
    have hrwindow : R / r₁ ≤ Real.exp (3 * H) := by
      calc R / r₁ = H * x := by dsimp [x, r₀]; field_simp
        _ ≤ Real.exp H * Real.exp (2 * H) := mul_le_mul hHex hx' hx.le (Real.exp_pos _).le
        _ = Real.exp (3 * H) := by rw [← Real.exp_add]; congr 1; ring
    have hlarge : B * Real.exp H < r₁ := by
      have hRbound := (div_le_iff₀ hr₁₀).1 hrwindow
      have hmul : B * Real.exp H * Real.exp (3 * H) < r₁ * Real.exp (3 * H) := by
        calc B * Real.exp H * Real.exp (3 * H) = B * Real.exp (4 * H) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ < R := hbig
          _ ≤ r₁ * Real.exp (3 * H) := by simpa [mul_comm] using hRbound
      exact lt_of_mul_lt_mul_right hmul (Real.exp_pos _).le
    have hr₁B : B < r₁ := (le_mul_of_one_le_right hB.le (Real.one_le_exp hH₀.le)).trans_lt hlarge
    let κ₁ := M.rateAt Rtop r₁
    obtain ⟨hκ₁, hlen₁⟩ := hrate r₁ (haI hr₁)
    have hrate₁ : M.IsGoodRate J T κ₁ := by
      refine ⟨hκ₁, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show M.length (.ofReal T) κ₁ = r₁ from hlen₁]
        have hE : 2 * Real.exp (2 * J.Λ) ≤ Real.exp H := by
          calc 2 * Real.exp (2 * J.Λ) ≤ Real.exp 1 * Real.exp (2 * J.Λ) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
            _ = Real.exp (1 + 2 * J.Λ) := (Real.exp_add _ _).symm
            _ ≤ Real.exp H := Real.exp_le_exp.mpr (by linarith)
        have ht := mul_le_mul_of_nonneg_left hE hB.le
        change 4 * M.s₀ * (2 * Real.exp (2 * J.Λ)) ≤ 4 * M.s₀ * Real.exp H at ht
        nlinarith only [ht, hlarge]
      · rw [show M.length (.ofReal T) κ₁ = r₁ from hlen₁]
        have hPInv : J.Λ ^ (-J.k) = P⁻¹ := Real.rpow_neg hΛ₀.le _
        rw [hPInv, inv_mul_eq_div]
        apply hr₁.2.trans
        calc r₀ = R / (P * J.Λ) := by rw [hPH]
          _ ≤ R / P := div_le_div_of_nonneg_left hR₀.le hP (le_mul_of_one_le_right hP.le hΛ₁)
          _ ≤ T / P := div_le_div_of_nonneg_right hRT hP.le
      · exact slope_at_min hM hT hδ.le hr₁B (fun s hs => haI ⟨hs.1, hs.2.trans hr₁.2⟩) (fun s hs => hmin ⟨hs.1, hs.2.trans hr₁.2⟩)
      · intro s hs'
        rw [show M.length (.ofReal T) κ₁ = r₁ from hlen₁] at hs'
        have hst := hs'.2.trans (hr₁.2.trans hr₀R)
        have hN := iht s hs'.1 hst
        rw [← nreal s hs'.1 (hs'.2.trans (hr₁.2.trans hr₀T))]
        apply ENNReal.ofReal_le_ofReal
        apply hN.trans
        have hCexp : J.Cstar ≤ Real.exp J.Λ := Real.exp_le_exp.mpr (by linarith)
        exact mul_le_mul_of_nonneg_right hCexp (zero_lt_one.trans_le (hone s (haI ⟨hs'.1, hs'.2.trans hr₁.2⟩))).le
      · intro s hs'
        rw [show M.length (.ofReal T) κ₁ = r₁ from hlen₁] at hs' ⊢
        have hs₀ := hB.trans_le hs'.1
        have hsA : 0 < A s := zero_lt_one.trans_le (hone s (haI ⟨hs'.1, hs'.2.trans hr₁.2⟩))
        have hh : Real.log (A r₁) - δ * Real.log r₁ ≤ Real.log (A s) - δ * Real.log s := hmin ⟨hs'.1, hs'.2.trans hr₁.2⟩
        have hh' : A r₁ ≤ (r₁ / s) ^ δ * A s := by
          have he : Real.log (A r₁) ≤ Real.log (r₁ / s) * δ + Real.log (A s) := by
            rw [Real.log_div hr₁₀.ne' hs₀.ne']
            linarith only [hh]
          have he' := (Real.log_le_iff_le_exp hA₁).1 he
          rwa [Real.exp_add, Real.exp_log hsA, ← Real.rpow_def_of_pos (div_pos hr₁₀ hs₀)] at he'
        change M.invMob Rtop κ₁ ≤ 4 * (r₁ / s) ^ δ * A s
        exact hh'.trans (by nlinarith only [mul_nonneg (Real.rpow_nonneg (div_nonneg hr₁₀.le hs₀.le) δ) hsA.le])
    let κ := 2 * κ₁
    let ℓ := M.length Rtop κ
    let R₁ := P * ℓ
    have hκ : 0 < κ := by dsimp [κ]; positivity
    have hκhalf : κ / 2 = κ₁ := by dsimp [κ]; ring
    have hℓ₀ : 0 < ℓ := (lengthSlopes M hM Rtop hRtop κ hκ).1
    have hℓr : ℓ ≤ r₁ := by
      rw [← hlen₁]
      exact hanti.antitoneOn hκ₁ hκ (by dsimp [κ]; linarith)
    have hhalf := (lengthSlopes M hM Rtop hRtop κ hκ).2.2.2.2.2.2.2.2.2.1
    rw [hκhalf, hlen₁] at hhalf
    have hrℓ : r₁ ≤ 2 * ℓ := by
      have hα := (alpha_bounds hM).1
      apply (Real.rpow_le_rpow_iff hr₁₀.le (by positivity) (by linarith : 0 < M.α)).1
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hℓ₀.le]
      exact hhalf.trans (mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hα) (Real.rpow_nonneg hℓ₀.le _))
    have hBℓ : B ≤ ℓ := by
      have hh : 2 ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
      have hh' := mul_le_mul_of_nonneg_left hh hB.le
      linarith only [hh', hlarge, hrℓ]
    have hℓR₁ : ℓ ≤ R₁ := le_mul_of_one_le_left hℓ₀.le hP₁
    have hR₁ : R₁ ≤ R / J.Λ := by
      calc R₁ ≤ P * r₀ := mul_le_mul_of_nonneg_left (hℓr.trans hr₁.2) hP.le
        _ = R / J.Λ := by dsimp [r₀]; rw [← hPH]; field_simp
    have hR₁T : R₁ ≤ T := hR₁.trans ((div_le_self hR₀.le hΛ₁).trans hRT)
    have hAell : 0 < A ℓ := zero_lt_one.trans_le (apos _ hℓ₀ ((mul_le_mul_of_nonneg_left (hℓR₁.trans hR₁) hD₀.le).trans (domain R hR hRT)))
    have hAeq : A ℓ = M.invMob Rtop κ := congrArg (M.invMob Rtop) (hinv κ hκ)
    have hsup : (⨆ s ∈ Icc B R₁, M.cost s) ≤ .ofReal (G * J.Cstar * A ℓ) := by
      refine iSup_le fun s => iSup_le fun hs' => ?_
      have hns : N s ≤ G * J.Cstar * A ℓ := by
        by_cases hsl : s ≤ ℓ
        · have hm := amono (hB.trans_le hs'.1) hsl ((mul_le_mul_of_nonneg_left (hℓR₁.trans hR₁) hD₀.le).trans (domain R hR hRT))
          calc N s ≤ J.Cstar * A s := iht s hs'.1 (hs'.2.trans hR₁)
            _ ≤ J.Cstar * A ℓ := mul_le_mul_of_nonneg_left hm hC₀.le
            _ ≤ G * J.Cstar * A ℓ := by nlinarith only [mul_nonneg (show 0 ≤ G - 1 by linarith) (mul_nonneg hC₀.le hAell.le)]
        · have hwin : s / ℓ ≤ Real.exp (4 * H) := by
            calc s / ℓ ≤ P := (div_le_iff₀ hℓ₀).2 (by simpa [R₁] using hs'.2)
              _ ≤ H := by rw [← hPH]; exact le_mul_of_one_le_right hP.le hΛ₁
              _ ≤ Real.exp (4 * H) := hHex4
          calc N s ≤ G * N ℓ := ngrow_short ℓ s hBℓ (le_of_not_ge hsl) (hs'.2.trans hR₁T) hwin
            _ ≤ G * (J.Cstar * A ℓ) := mul_le_mul_of_nonneg_left (iht ℓ hBℓ (hℓR₁.trans hR₁)) hG₀.le
            _ = G * J.Cstar * A ℓ := by ring
      rw [← nreal s hs'.1 (hs'.2.trans hR₁T)]
      exact ENNReal.ofReal_le_ofReal hns
    have hupper := hu T κ hTm (by rwa [hκhalf])
    change M.cost R₁ ≤ .ofReal U * (.ofReal (J.Λ ^ (M.α * J.k) * M.invMob Rtop κ) + .ofReal J.Λ⁻¹ * ⨆ s ∈ Icc B R₁, M.cost s) at hupper
    rw [← hAeq] at hupper
    have hup : N R₁ ≤ U * (J.Λ ^ (M.α * J.k) * A ℓ + J.Λ⁻¹ * (G * J.Cstar * A ℓ)) := by
      have he : M.cost R₁ ≤ .ofReal U * (.ofReal (J.Λ ^ (M.α * J.k) * A ℓ) + .ofReal J.Λ⁻¹ * .ofReal (G * J.Cstar * A ℓ)) := hupper.trans (by gcongr)
      have hi : 0 ≤ J.Λ⁻¹ := inv_nonneg.mpr hΛ₀.le
      rw [← ENNReal.ofReal_mul hi] at he
      have hv : 0 ≤ J.Λ ^ (M.α * J.k) * A ℓ := mul_nonneg (Real.rpow_nonneg hΛ₀.le _) hAell.le
      have hw : 0 ≤ J.Λ⁻¹ * (G * J.Cstar * A ℓ) := mul_nonneg hi (mul_nonneg (mul_nonneg hG₀.le hC₀.le) hAell.le)
      rw [← ENNReal.ofReal_add hv hw, ← ENNReal.ofReal_mul hU.le] at he
      rw [← nreal R₁ (hBℓ.trans hℓR₁) hR₁T] at he
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hU.le (add_nonneg hv hw))).1 he
    have hpow : J.Λ ^ (M.α * J.k) ≤ J.Cstar / J.Λ := by
      apply (le_div_iff₀ hΛ₀).2
      calc J.Λ ^ (M.α * J.k) * J.Λ = J.Λ ^ (M.α * J.k + 1) := by rw [Real.rpow_add hΛ₀, Real.rpow_one]
        _ ≤ J.Λ ^ (10 * J.k) := Real.rpow_le_rpow_of_exponent_le hΛ₁ (by nlinarith only [(alpha_bounds hM).2, hk, mul_nonneg (sub_nonneg.mpr (alpha_bounds hM).2) (show 0 ≤ J.k by linarith)])
        _ ≤ J.Cstar := hstar
    have hwin : R / R₁ ≤ Real.exp (4 * H) := by
      have hrR₁ : r₁ ≤ 2 * R₁ := hrℓ.trans (mul_le_mul_of_nonneg_left hℓR₁ (by norm_num))
      have hRbound := (div_le_iff₀ hr₁₀).1 hrwindow
      apply (div_le_iff₀ (hℓ₀.trans_le hℓR₁)).2
      calc R ≤ Real.exp (3 * H) * r₁ := hRbound
        _ ≤ Real.exp (3 * H) * (2 * R₁) := mul_le_mul_of_nonneg_left hrR₁ (Real.exp_pos _).le
        _ = (2 * Real.exp (3 * H)) * R₁ := by ring
        _ ≤ Real.exp (4 * H) * R₁ := by
          gcongr
          calc 2 * Real.exp (3 * H) ≤ Real.exp H * Real.exp (3 * H) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp H]) (Real.exp_pos _).le
            _ = Real.exp (4 * H) := by rw [← Real.exp_add]; congr 1; ring
    have hucoef : G * U * (1 + G) ≤ J.Λ := hΛu
    have hN : N R ≤ J.Cstar * A ℓ := by
      calc N R ≤ G * N R₁ := ngrow_short R₁ R (hBℓ.trans hℓR₁) (hR₁.trans (div_le_self hR₀.le hΛ₁)) hRT hwin
        _ ≤ G * (U * (J.Λ ^ (M.α * J.k) * A ℓ + J.Λ⁻¹ * (G * J.Cstar * A ℓ))) := mul_le_mul_of_nonneg_left hup hG₀.le
        _ ≤ G * (U * (J.Cstar / J.Λ * A ℓ + J.Λ⁻¹ * (G * J.Cstar * A ℓ))) := by gcongr
        _ = (G * U * (1 + G)) * (J.Cstar * A ℓ / J.Λ) := by ring
        _ ≤ J.Λ * (J.Cstar * A ℓ / J.Λ) := mul_le_mul_of_nonneg_right hucoef (div_nonneg (mul_nonneg hC₀.le hAell.le) hΛ₀.le)
        _ = J.Cstar * A ℓ := by field_simp
    exact hN.trans (mul_le_mul_of_nonneg_left (amono hℓ₀ (hℓR₁.trans hR₁) (domain R hR hRT)) hC₀.le)
  have hind (n : ℕ) : ∀ r, B ≤ r → r ≤ T → r ≤ B * Real.exp (4 * H) * (2 : ℝ) ^ n → N r ≤ J.Cstar * A (r / J.Λ) := by
    induction n with
    | zero => intro r hr hrT h; exact hbase r hr hrT (by simpa using h)
    | succ n ih =>
      intro r hr hrT h
      by_cases hshort : r ≤ B * Real.exp (4 * H)
      · exact hbase r hr hrT hshort
      · apply hstep r hr hrT (lt_of_not_ge hshort)
        intro s hs hsr
        have hs₀ := hB.trans_le hs
        have hr₀ := hB.trans_le hr
        have hs' : s ≤ r / 2 := hsr.trans (div_le_div_of_nonneg_left hr₀.le (by norm_num) (by linarith))
        apply ih s hs (hs'.trans ((div_le_self hr₀.le (by norm_num)).trans hrT))
        rw [pow_succ] at h
        linarith only [hs', (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hs', h]
  intro r hr hrT
  have hr₀ := hB.trans_le hr
  have hv := valid (r / J.Λ) (div_pos hr₀ hΛ₀) (domain r hr hrT)
  obtain ⟨hκ, hl⟩ := hrate _ hv
  refine ⟨⟨div_pos hr₀ hΛ₀, _, hκ, hl⟩, ?_⟩
  have hN : N r ≤ J.Cstar * A (r / J.Λ) := by
    by_cases hshort : r ≤ B * Real.exp (4 * H)
    · exact hbase r hr hrT hshort
    · have hp : 0 < B * Real.exp (4 * H) := mul_pos hB (Real.exp_pos _)
      obtain ⟨n, _, hn⟩ := exists_nat_pow_near ((one_le_div hp).2 (le_of_not_ge hshort)) (by norm_num : (1 : ℝ) < 2)
      exact hind (n + 1) r hr hrT (by simpa [mul_comm] using ((div_lt_iff₀ hp).1 hn).le)
  rw [← nreal r hr hrT]
  exact ENNReal.ofReal_le_ofReal hN

end Induction

open Induction in
theorem costInverseMobility_of (h1 : Phi44Eps.UpperJunction.Stmt) (_h2 : Phi44Eps.LowerJunction.Stmt) : Phi44Eps.CostInverseMobility.Stmt := by
  intro K
  obtain ⟨D, hD, hsettings⟩ := cost_settings K
  obtain ⟨U, hU, hupper⟩ := h1 K
  let G := D * Real.exp 1
  let C := D * G
  have hD₀ : 0 < D := by linarith
  have hG : D ≤ G := le_mul_of_one_le_right hD₀.le (Real.one_le_exp (by norm_num))
  have hC : D ≤ C := le_mul_of_one_le_right hD₀.le (by linarith)
  have hC₀ : 0 < C := hD₀.trans_le hC
  refine ⟨C, hC₀, ?_⟩
  let Q := max (4 * D) (max (D * D * G) (G * U * (1 + G)))
  refine ((hsettings.and hupper).with_conditions 0 (fun _ => Q)).mono fun J M Rmax ⟨⟨_, hk, hΛ₁, hΛQ, hstar⟩, ⟨hM, hstart, hg, hs, _⟩, hu⟩ => ?_
  have hk' : 3 ≤ J.k := by norm_num [junctionC₄, junctionC₃] at hk; linarith
  have hΛ : 4 * D ≤ J.Λ := (le_max_left _ _).trans hΛQ
  have hΛg : D * D * G ≤ J.Λ := (le_max_left _ _).trans ((le_max_right _ _).trans hΛQ)
  have hΛu : G * U * (1 + G) ≤ J.Λ := (le_max_right _ _).trans ((le_max_right _ _).trans hΛQ)
  intro r T hr hrT hT
  have H := main_bound hM hD hU hk' hΛ hΛg hΛu hstar hstart hg hs hu (hr.trans hrT) hT r hr hrT
  refine ⟨H, fun hCr => ?_⟩
  have hr₀ : 0 < r := by linarith [hM.s₀_pos]
  have hDr : D * r ≤ T := (mul_le_mul_of_nonneg_right hC hr₀.le).trans hCr
  have hrD : r ≤ D * r := le_mul_of_one_le_left hr₀.le (by linarith)
  obtain ⟨hκ, hl, ha⟩ := hs (D * r) T r (hr.trans hrD) hDr hT hr₀ le_rfl
  obtain ⟨_, _, _, hrates, hmono, hpos, _⟩ := lengthBijection M hM (.ofReal T) (ENNReal.ofReal_le_ofReal (hr.trans hrT))
  have hL : r ∈ Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal T) 0] ^ (1 / M.α)) := by
    have H := (lengthBijection M hM (.ofReal T) (ENNReal.ofReal_le_ofReal (hr.trans hrT))).1.mapsTo (show M.rateAt (.ofReal T) r ∈ Ioi 0 from hκ)
    rwa [hl] at H
  have hL' : r / J.Λ ∈ Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal T) 0] ^ (1 / M.α)) := ⟨div_pos hr₀ (by linarith), (div_le_self hr₀.le hΛ₁).trans_lt hL.2⟩
  refine ⟨⟨hr₀, _, hκ, hl⟩, H.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmono hL' hL (div_le_self hr₀.le hΛ₁)) (Real.exp_pos _).le)), ?_⟩
  obtain ⟨hH, _, _, hβ, hsmall, _⟩ := window_numbers hD hk' hΛ
  have hDexp : D ≤ Real.exp (4 * J.Λ ^ (J.k + 1)) := by linarith [Real.add_one_le_exp (4 * J.Λ ^ (J.k + 1))]
  have hg' := (hg r (D * r) hr hrD (hDr.trans hT)).1
  rw [mul_div_cancel_right₀ _ hr₀.ne'] at hg'
  have hfactor := growth_factor hD₀.le hβ hsmall hD₀ hDexp
  calc .ofReal (M.invMobAt (.ofReal T) r) ≤ .ofReal D * M.cost (D * r) := ha
    _ ≤ .ofReal D * (.ofReal G * M.cost r) := by gcongr; exact hg'.trans (by gcongr)
    _ = .ofReal C * M.cost r := by rw [← mul_assoc, ← ENNReal.ofReal_mul hD₀.le]

end Phi44Eps.Proofs
