module

public import SigmaModel.Proofs.Screen.Printed.LinesCount
public import SigmaModel.Proofs.Screen.GridScore.UniformEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The energy of the source rotations for grid lines in a square (L6102-L6113)

The argument of `ScreenGridScore.uniform_energy`, with the count of `LinesCount` in place of the one
which uses divisibility of the periods.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenPrintedLines

open Bg FormCalc ScreenHoleLabelEnergy ScreenGridScore

variable {n t w : ℕ}

private theorem combine_levels {n t w L J k : ℕ} (hn : 0 < n) (hL : 2 ≤ L)
    (β : ℝ) (X : Finset (Site t w)) (Dslow : Finset (Site t w))
    (R : ℕ → Finset (Site t w)) (s : Site t w → ℝ) (A : Fin n × Fin n)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (U W Z T : ℝ) (hU : 0 < U) (hW : 0 < W) (hZ : 0 < Z) (hT : 1 ≤ T)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hcover : ∀ x ∈ X, x ∈ Dslow ↔ ¬ ∃ i ≤ J + k / 2, x ∈ R i) :
    let p := J + k / 2
    let S := L ^ (J + k)
    let h := (L : ℝ) ^ p
    let b := 1 + Real.log (h / (L ^ J : ℕ))
    let d := 1 + Real.log ((S : ℝ) / (L ^ J : ℕ))
    let logL := Real.log (L : ℝ)
    let C := 6 * (U * 12 * (1 + 4 * logL) + W * (2 + logL) + 2 * Z) + 1
    let V i η := screenRotation (screenWeightedLaw β X η (fun _ => 1))
      β (fun x : X => s x) (source X (if i ≤ p then R i else Dslow)) (planeGen A.1 A.2)
    let H i := ∫ η, screenLabelEnergy β (fun x : X => s x) (V i η) Finset.univ ∂μ
    (∀ i < p, H i ≤ (U * T * S) * screenLog (L ^ p : ℕ) ((L : ℝ) ^ i) * (L : ℝ) ^ i) →
    H p ≤ W * T * (S : ℝ) ^ 2 / b →
    H (p + 1) ≤ Z * T * S * h →
    let F := fun η => screenLabelEnergy β (fun x : X => s x)
      (screenRotation (screenWeightedLaw β X η (fun _ => 1)) β (fun x : X => s x)
        Finset.univ (planeGen A.1 A.2)) Finset.univ
    Integrable F μ ∧ (∫ η, F η ∂μ) ≤ C * T * (S : ℝ) ^ 2 / d := by
  classical
  intro p S h b d logL C V H hlow htop hslowSites F
  have hT₀ : 0 ≤ T := by linarith
  have hL₁ : 0 < L := by omega
  have hS : 0 < S := pow_pos hL₁ _
  have hh : 0 < h := by dsimp [h]; positivity
  have hl : 0 ≤ logL := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlogbounds := top_log_compare (J := J) (k := k) hL
  have hb : 1 ≤ b := hlogbounds.1
  have hb₀ : 0 < b := by linarith
  have hd' : 1 ≤ d := by simpa only [d, S, Nat.cast_pow] using hlogbounds.2.1
  have hdb : d ≤ (2 + logL) * b := by
    simpa only [d, S, Nat.cast_pow, logL, b, h, p] using hlogbounds.2.2
  let v := W * T * (S : ℝ) ^ 2 / (b * h ^ 2)
  let z := Z * T * (S : ℝ) / h
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hvh : v * h ^ 2 = W * T * (S : ℝ) ^ 2 / b := by
    unfold v
    field_simp
  have hzh : z * h ^ 2 = Z * T * S * h := by
    unfold z
    field_simp
  have hsum := assemble_integral (β := β) hn zero_le_one
    FibreLabelsMeasurable.proof (J := p) (j := p) hL le_rfl (U * T * S) v z h
    (by positivity) hv hz (by positivity) le_rfl le_rfl X Dslow R hdisj hcover s Finset.univ A
    (fun _ => 1) measurable_const (fun _ => le_rfl) μ H (fun _ => rfl) hlow
    (by rw [hvh]; exact htop)
    (by change H (p + 1) ≤ z * h ^ 2; rw [hzh]; exact hslowSites)
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  have he : screenLog (L ^ p : ℕ) ((L : ℝ) ^ p) = 1 := by
    rw [log_scale hL p p le_rfl]
    simp
  rw [he, mul_one, add_mul, hvh, hzh]
  have hhS : h * d ≤ 2 * (S : ℝ) := by
    simpa only [h, p, d, S, Nat.cast_pow] using strip_log_compare (J := J) (k := k) hL
  change _ ≤ C * T * (S : ℝ) ^ 2 / d
  apply (le_div_iff₀ (by linarith : 0 < d)).2
  have h1 := mul_le_mul_of_nonneg_left hhS
    (show 0 ≤ U * T * S * 6 * (1 + 4 * logL) by positivity)
  have h2 : (W * T * (S : ℝ) ^ 2 / b) * d ≤ W * T * (S : ℝ) ^ 2 * (2 + logL) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < b)]
    nlinarith only [mul_le_mul_of_nonneg_left hdb (show 0 ≤ W * T * (S : ℝ) ^ 2 by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hhS (show 0 ≤ Z * T * S by positivity)
  dsimp [C]
  nlinarith only [h1, h2, h3, show 0 ≤ T * (S : ℝ) ^ 2 by positivity]


theorem uniform_energy (hDecrease : ScreenDecrease.Stmt)
    (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ),
      IsScreenScaleData n L J K β B →
      ∀ (t w k : ℕ), let S := L ^ (J + k)
      IsScreenBox t w (10 * S) →
      ∀ (a : Site t w) (gr gs : ℕ), let X := square a (10 * S)
      let E := screenLines a S gr gs X
      let p := J + k / 2
      ∀ A ∈ planes n, ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L (L ^ J) J β B X μ
      M < ⊤ → ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
      let s := screenSpeed (L ^ p) ε (1 / 100) E
      let F := fun η => screenLabelEnergy β (fun x : X => s x)
        (screenRotation (screenWeightedLaw β X η (fun _ => 1)) β (fun x : X => s x)
          Finset.univ (planeGen A.1 A.2)) Finset.univ
      Integrable F μ ∧
        (∫ η, F η ∂μ) ≤ C * M.toReal * (S : ℝ) ^ 2 /
          (1 + Real.log ((S : ℝ) / (L ^ J : ℕ))) := by
  classical
  obtain ⟨Cd, hCd, hdec⟩ := hDecrease n L hn hL K hK
  obtain ⟨Cl, hCl, hslow⟩ := ScreenSlowEnergy.proof n hn
  obtain ⟨Cs, hCs, hsmall⟩ := ScreenSmallEnergy.proof n hn
  let N := (n : ℝ) - 1
  have hN : 0 < N := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [N]
    linarith
  let Ct := max 1 Cd
  have hCt : 0 < Ct := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let F₀ := Cl * (4 * L : ℝ) ^ 2 * N
  let G := 240 * (800 * (L : ℝ) + 1)
  let U := F₀ * Ct * G
  let W := 100 * F₀ * Ct
  let Z := Cs * K * 48240
  let logL := Real.log (L : ℝ)
  have hl : 0 ≤ logL := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  let C := 6 * (U * 12 * (1 + 4 * logL) + W * (2 + logL) + 2 * Z) + 1
  have hF₀ : 0 < F₀ := by unfold F₀; positivity
  have hU : 0 < U := by unfold U G; positivity
  have hW : 0 < W := by unfold W; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro β B J hd t w k S hbox a gr gs X E p A hA μ _ hμ M hM ε hε hεloc s F
  let h : ℝ := (L : ℝ) ^ p
  let R i := screenBoxRetained X a L p i s
  let Dslow := screenSlowSites X s
  let V i η := screenRotation (screenWeightedLaw β X η (fun _ => 1))
    β (fun x : X => s x) (source X (if i ≤ p then R i else Dslow)) (planeGen A.1 A.2)
  let H i := ∫ η, screenLabelEnergy β (fun x : X => s x) (V i η) Finset.univ ∂μ
  let b := 1 + Real.log (h / (L ^ J : ℕ))
  let d := 1 + Real.log ((S : ℝ) / (L ^ J : ℕ))
  let T := M.toReal
  have hT : 1 ≤ T := by
    simpa using ENNReal.toReal_mono hM.ne (show 1 ≤ M from le_sup_left)
  have hT₀ : 0 ≤ T := by linarith
  have hL₁ : 0 < L := by omega
  have hS : 0 < S := pow_pos hL₁ _
  have hβ : 0 < β := by linarith [hd.1]
  have hJp : J ≤ p := by dsimp [p]; omega
  have hp : p ≤ J + k := by dsimp [p]; omega
  have hh : 1 ≤ h := one_le_pow₀ (by exact_mod_cast hL₁)
  have hdiv : L ^ p ∣ 10 * S :=
    (pow_dvd_pow L hp).trans (dvd_mul_left _ _)
  have hEX : E ⊆ X := Finset.filter_subset _ _
  have ht : t = 0 ∨ 10 * S + 2 ≤ t := hbox.2.1.imp id ((le_max_right _ _).trans)
  have hw : w = 0 ∨ 10 * S + 2 ≤ w := hbox.2.2.imp id ((le_max_right _ _).trans)
  obtain ⟨hRet, hnear, hsub, hcover, hdisj⟩ :=
    retainedBox L hL (1 / 100) (by norm_num) (by norm_num) p (10 * S) t w
      hdiv hbox a E hEX ε hε hεloc
  have hperiod (m : ℕ) (hm : m = 0 ∨ max 3 (10 * S + 2) ≤ m) :
      m = 0 ∨ 3 ≤ m := hm.imp id ((le_max_left _ _).trans)
  have hs := ScreenSpeed.proof (1 / 100) (by norm_num) (by norm_num) t w
    (hperiod t hbox.2.1) (hperiod w hbox.2.2) h ε hh hε hεloc X E hEX
  have hpos (x : Site t w) : 0 < s x := (hs.1 x).1
  have hlip (x y : Site t w) (hxy : siteDist x y ≤ 1) :
      |s x - s y| ≤ 1 / 100 := (hs.2.2.1 x y).trans (by
        have : (siteDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
        linarith)
  have hRX (i : ℕ) : R i ⊆ X := Finset.filter_subset _ _
  have htiles (i : ℕ) (hi : i ≤ p) : ∃ Q, Tiles (R i) (L ^ i) Q :=
    cell_tiles a (hRX i) (fun x hx => ⟨tile_mem_self hbox (pow_pos hL₁ _) hx,
      fun y hy => tile_eq_at_member hbox (pow_pos hL₁ _)
        ((pow_dvd_pow L hi).trans hdiv) dvd_rfl hx hy⟩) (hsub i hi)
  let hdata : RetainedEnergyData β X s A μ :=
    ⟨R, p, L, Cl, hCl, hL, hn, hβ, hA, hμ, fun i hi x hx => (hRet i hi x hx).1,
      htiles, hRX, fun i hi => low_bound FibreLabelsMeasurable.proof hn hβ Cl hslow
        X ∅ (R i) s hpos hlip (by simp) (by positivity)
        (fun x hx y hy => by simpa only [Nat.cast_pow] using (hRet i hi x hx).2 y hy)
        A hA Finset.univ (fun _ => 1) (fun _ => 0) (unitWeight β hd.1 X) μ⟩
  have hlevel (i : ℕ) (hi : i ≤ p) {r v : ℝ} (hr : 0 < r) (hre : r ≤ (L : ℝ) ^ i)
      (htrace : ∀ a', square a' (L ^ i) ⊆ X →
        (∫ η, β * traceRatio β r a' (L ^ i) η ∂μ) ≤ v) :
      H i ≤ F₀ * (R i).card * v := by
    simpa only [F₀, N, H, V, ite_eq_left hi, hdata] using
      retained_energy hdata hi hr hre htrace
  have hhigh (i : ℕ) (hi : i ≤ p) (hJi : J ≤ i) (a' : Site t w)
      (ha' : square a' (L ^ i) ⊆ X) :
      (∫ η, β * traceRatio β ((L : ℝ) ^ i) a' (L ^ i) η ∂μ) ≤
        Cd * T / (1 + Real.log ((L : ℝ) ^ i / (L ^ J : ℕ))) := by
    have hiS : L ^ i ≤ 10 * S := by
      have h' : L ^ i ≤ S := Nat.pow_le_pow_right hL₁ (hi.trans hp)
      omega
    have hbox' : IsScreenBox t w (L ^ i) :=
      ⟨pow_pos hL₁ _, hbox.2.1.imp id (fun ht => le_trans (max_le_max le_rfl (by omega)) ht),
        hbox.2.2.imp id (fun hw => le_trans (max_le_max le_rfl (by omega)) hw)⟩
    exact average_high_trace hn hJi hL hd Cd hCd.le hdec X a' ha' hbox' μ hμ hM
  have hlogbounds := top_log_compare (J := J) (k := k) hL
  have hb : 1 ≤ b := hlogbounds.1
  have hb₀ : 0 < b := by linarith
  have hlow (i : ℕ) (hi : i < p) :
      H i ≤ (U * T * S) * screenLog (L ^ p : ℕ) ((L : ℝ) ^ i) * (L : ℝ) ^ i := by
    let bᵢ := screenLog (L ^ p : ℕ) ((L : ℝ) ^ i)
    have hbᵢ : 1 ≤ bᵢ := log_pos _ _
    have hC : 0 ≤ Ct * T * bᵢ := by positivity
    have hE : H i ≤ F₀ * (R i).card * (Ct * T * bᵢ) := by
      by_cases hij : i ≤ J
      · have hBi := (hd.2.2 i hij).1
        refine hlevel i hi.le (r := (L : ℝ) ^ i / B i) (by positivity)
          (div_le_self (by positivity) hBi) fun a' ha' => ?_
        have he := trace_mean TraceRatioBounds.proof hn hβ hL hij hBi X a' ha' μ hM
        refine he.trans ?_
        exact mul_le_mul (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) Cd) (by linarith : 0 ≤ T))
          (log_mono_entry hL hJp i) (by linarith [log_pos (L ^ J : ℕ) ((L : ℝ) ^ i)])
          (by positivity)
      · refine hlevel i hi.le (r := (L : ℝ) ^ i) (by positivity) le_rfl fun a' ha' => ?_
        have he := hhigh i hi.le (by omega) a' ha'
        have hlog : 1 ≤ 1 + Real.log ((L : ℝ) ^ i / (L ^ J : ℕ)) := by
          rw [log_ratio hL (by omega : J ≤ i)]
          linarith [mul_nonneg (Nat.cast_nonneg (i - J)) hl]
        refine (he.trans (div_le_self (by positivity) hlog)).trans ?_
        exact (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Cd) (by linarith : 0 ≤ T)).trans
          (le_mul_of_one_le_right (by positivity) hbᵢ)
    have hc := ScreenPrintedLines.retained_card hS ht hw a gr gs (R i) (hRX i) hL (hnear i hi)
    calc
      H i ≤ F₀ * (R i).card * (Ct * T * bᵢ) := hE
      _ ≤ F₀ * (G * S * (L : ℝ) ^ i) * (Ct * T * bᵢ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hF₀.le) hC
      _ = _ := by dsimp [U]; ring
  have htop : H p ≤ W * T * (S : ℝ) ^ 2 / b := by
    have hE : H p ≤ F₀ * (R p).card * (Ct * T / b) := by
      refine hlevel p le_rfl (r := h) (by positivity) le_rfl (fun a' ha' => ?_)
      exact (hhigh p le_rfl hJp a' ha').trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right (1 : ℝ) Cd) (by linarith : 0 ≤ T)) (by linarith))
    have hc : ((R p).card : ℝ) ≤ 100 * (S : ℝ) ^ 2 := by
      have h' := (Finset.card_le_card (hRX p)).trans (square_card_le a (10 * S))
      exact (Nat.cast_le (α := ℝ)).mpr h' |>.trans_eq (by push_cast; ring)
    calc
      _ ≤ F₀ * (100 * (S : ℝ) ^ 2) * (Ct * T / b) :=
        hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hF₀.le) (by positivity))
      _ = _ := by dsimp [W]; ring
  have hslowSites : H (p + 1) ≤ Z * T * S * h := by
    have he (η : Config (Site t w) n) := slow_energy hn hd.1 Cs hCs.le hsmall
      X s hpos hlip A hA η
    have hi := (fibre_integrable (β := β) FibreLabelsMeasurable.proof (by omega) X
      (fun _ => 1) measurable_const (fun _ => le_rfl) zero_le_one (fun x : X => s x)
      Finset.univ (source X Dslow) _ (plane_skew A) μ).1
    have h₁ : H (p + 1) ≤ Cs * β * Dslow.card := by
      simp only [H, V, ite_eq_right (show ¬ p + 1 ≤ p by omega)]
      simpa using integral_mono hi (integrable_const (Cs * β * Dslow.card)) he
    have hc : (Dslow.card : ℝ) ≤ 48240 * S := by
      exact_mod_cast ScreenPrintedLines.slow_card S hS ht hw a gr gs (h := h) (by exact hh) hε
    have hβ' := beta_le_top hL hJp hK.le hd
    calc
      _ ≤ Cs * (K * h) * (48240 * S) := h₁.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hβ' hCs.le) hc (by positivity) (by positivity))
      _ ≤ _ := by
        dsimp [Z]
        nlinarith only [mul_le_mul_of_nonneg_right hT
          (show 0 ≤ Cs * K * 48240 * S * h by positivity)]
  exact combine_levels (by omega) hL β X Dslow R s A μ U W Z T hU hW hZ hT hdisj hcover
    hlow htop hslowSites

end SigmaModel.ScreenPrintedLines
