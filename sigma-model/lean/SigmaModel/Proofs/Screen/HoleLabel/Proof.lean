module

public import SigmaModel.Proofs.Screen.HoleLabel.Assembly
public import SigmaModel.Proofs.Screen.HoleLabel.Average
import SigmaModel.Proofs.Cluster.Geometry.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ScreenHoleLabelEnergy, the label estimate of e.scr.hole at L5869–L5886. -/

public section

open MeasureTheory
open scoped ENNReal ENat

namespace SigmaModel

open Bg FormCalc ScreenHoleLabelEnergy

private theorem real_pow_le {L i j : ℕ} (hL : 2 ≤ L) (hij : i ≤ j) :
    (L : ℝ) ^ i ≤ (L : ℝ) ^ j :=
  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) hij

private theorem finish_scalar (C₁ C₂ C₃ l T b R r : ℝ) (hC₂ : 0 ≤ C₂)
    (hl : 0 ≤ l) (hT : 0 ≤ T) (hr : 0 ≤ r) (hR : R ≤ r) :
    6 * (C₂ * T * b * R * 6 * (1 + 4 * l) * b * r +
      (C₁ * T * b ^ 2 + C₃ * T * b ^ 2) * r ^ 2) ≤
      (6 * (C₂ * 6 * (1 + 4 * l) + (C₁ + C₃))) * T * b ^ 2 * r ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hr)
    (show 0 ≤ C₂ * 6 * (1 + 4 * l) * (T * b ^ 2) by positivity)
  nlinarith only [h]

theorem ScreenHoleLabelEnergy.proof_of (hSmooth : CostSmooth.Stmt)
    (hRetained : ScreenRetainedBox.Stmt) (hBall : ScreenBallEnergy.Stmt)
    (hSlow : ScreenSlowEnergy.Stmt) (hSmall : ScreenSmallEnergy.Stmt)
    (hSub : CostSubWeighted.Stmt) (hScale : SpeedScale.Stmt) (hCost : BoxCost.Stmt)
    (hTrace : TraceRatioBounds.Stmt) (hFibre : FibreLabelsMeasurable.Stmt) :
    ScreenHoleLabelEnergy.Stmt := by
  classical
  intro n L hn hL K hK
  obtain ⟨Ct, hCt, ht⟩ := hRetained L hL
  obtain ⟨Cb, hCb, hball⟩ := hBall n hn
  obtain ⟨Cl, hCl, hslow⟩ := hSlow n hn
  obtain ⟨Cs, hCs, hsmall⟩ := hSmall n hn
  let M := ⌈100 * Ct⌉₊
  let G := 4 * (M : ℝ) * (17 + (M : ℝ))
  let N := (n : ℝ) - 1
  have hN : 0 < N := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [N]
    linarith
  have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by
    exact_mod_cast (by omega : 1 ≤ L))
  let C₁ := Cb * N * 9
  let C₂ := Cl * Ct ^ 2 * N * G
  let C₃ := Cs * K * 104976
  let C := 6 * (C₂ * 6 * (1 + 4 * Real.log L) + (C₁ + C₃))
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, G]; positivity
  have hC₃ : 0 < C₃ := by dsimp [C₃]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro β B J hd t w k hJk hbox a y b j hj X r₀ h E hb hne _ A hA μ inst hμ T hT
    ε r hε hε' hr s W F
  have hβ : 0 < β := zero_lt_one.trans_le hd.1
  have hLj : 0 < L := by omega
  have hh : 1 ≤ h := Nat.pos_of_ne_zero (pow_ne_zero _ hLj.ne')
  have hr₀ : 1 ≤ r₀ := Nat.pos_of_ne_zero (pow_ne_zero _ hLj.ne')
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hr₀' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hh₀ : (0 : ℝ) < h := zero_lt_one.trans_le hh'
  have hhr : (h : ℝ) ≤ r := by
    have hp : (h : ℝ) ≤ r₀ := by simpa only [h, r₀, Nat.cast_pow] using real_pow_le hL hj
    linarith
  have hrr : (r₀ : ℝ) ≤ r := by linarith
  have hr' : 1 ≤ r := by linarith
  have ht' : t = 0 ∨ 3 ≤ t := hbox.2.1.imp_right ((le_max_left _ _).trans ·)
  have hw' : w = 0 ∨ 3 ≤ w := hbox.2.2.imp_right ((le_max_left _ _).trans ·)
  have hEX : E ⊆ X := Finset.filter_subset _ _
  obtain ⟨hs, hsE, hlip, _⟩ := ScreenSpeed.proof (1 / 100) (by norm_num) (by norm_num)
    t w ht' hw' h ε hh' hε hε' X E hEX
  have hlip' (x z : Site t w) (hdist : siteDist x z ≤ 1) : |s x - s z| ≤ 1 / 100 := by
    have hz : (siteDist x z : ℝ) ≤ 1 := by exact_mod_cast hdist
    linarith [hlip x z]
  obtain ⟨f, hf, hfl, hfr, hfw⟩ := trace_potential hSmooth hn hβ
    (show 0 < (h : ℝ) / B j by have := (hd.2.2 j hj).1; positivity)
    b h hh X E hEX hne
  have hB (i : ℕ) (hi : i ≤ J) : 1 ≤ B i := (hd.2.2 i hi).1
  obtain ⟨hmW, hW⟩ := traceWeight_bounds (n := n) hTrace hn hβ hL j (hB j hj) b
  have hW' : W = traceWeight L j β (B j) b := by
    funext q
    simp [W, h, traceWeight]
  have hF : WeightData β X E W f := ⟨hf, hfl, hfr, hfw, by simpa only [hW'] using hW⟩
  let R := fun i => screenBoxRetained X a L j i s
  let S := screenSlowSites X s
  let O := observed X y r h s
  let bj := screenLog r₀ ((L : ℝ) ^ j)
  have hbj : 0 ≤ bj := zero_le_one.trans (log_pos ..)
  have hTX : square b (L ^ j) ⊆ X := hb.trans hEX
  let H (i : ℕ) := ∫ η, screenLabelEnergy β (fun x : X => s x)
    (screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
      (source X (if i ≤ j then R i else S)) (planeGen A.1 A.2)) O ∂μ
  have hs' : s = screenSpeed ((L : ℝ) ^ j) ε (1 / 100) E := by simp [s, h]
  have hRet := ht (1 / 100) (by norm_num) (by norm_num) j k t w
    (hj.trans hJk) hbox a E hEX ε hε hε'
  dsimp only at hRet
  rw [← hs'] at hRet
  obtain ⟨hRs, hRn, hRc, hSR, hRd⟩ := hRet
  have hRX (i) : R i ⊆ X := Finset.filter_subset _ _
  have hRE (i) (hi : i ≤ j) : Disjoint (R i) E := by
    apply Finset.disjoint_left.mpr
    intro x hx hxe
    have hp := (hRs i hi x hx).1
    have hi₁ : (1 : ℝ) ≤ (L ^ i : ℕ) := by exact_mod_cast (pow_pos hLj i)
    have he : s x = ε := (hsE x hxe).1
    rw [he] at hp
    linarith
  have hpartition (i) (hi : i ≤ j) : ∃ Q, Tiles (R i) (L ^ i) Q :=
    cell_tiles a (hRX i) (cell_properties hL (hi.trans (hj.trans hJk)) hbox a) (hRc i hi)
  have tile_bound (i) (hi : i ≤ j) (Q : Finset (Site t w))
      (hQ : Tiles (Q.biUnion fun c => square c (L ^ i)) (L ^ i) Q)
      (hQR : Q.biUnion (fun c => square c (L ^ i)) ⊆ R i) :
      ((L : ℝ) ^ i) ^ 2 * (∫ η, minCost (fun x : X => s x / √β)
        (screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
          (source X (Q.biUnion fun a => square a (L ^ i))) (planeGen A.1 A.2)) ∂μ) ≤
        N * T.toReal * screenLog r₀ ((L : ℝ) ^ i) * bj *
          ((Q.biUnion fun c => square c (L ^ i)).card : ℝ) := by
    have hQ' (c) (hc : c ∈ Q) : square c (L ^ i) ⊆ R i := (tiles_subset hQ hc).trans hQR
    let W₀ := traceWeight (n := n) L j β (B j) b
    have hint := (fibre_integrable (β := β) hFibre (by omega) X W₀ hmW
      (fun q => (hW q).2) hβ.le (fun x : X => s x) ∅
      (source X (Q.biUnion fun c => square c (L ^ i))) _ (plane_skew A) μ).2.1
    have hf₀ (q : Config (Site t w) n) :
        traceWeight L j β (B j) b q = Real.exp (-f (fun x : X => (q x : Amb n))) :=
      (congrFun hW' q).symm.trans (hF.identity q)
    have h := averaged_tiles hSub hScale hCost hTrace hn hβ hL (hi.trans hj) hj
      (hB i (hi.trans hj)) (hB j hj) X E Q b hTX hQ
      (fun c hc => ⟨(hQ' c hc).trans (hRX i), (hRE i hi).mono_left (hQ' c hc)⟩)
      s (fun c hc x hx => (hRs i hi x (hQ' c hc hx)).1) A hA f hf hfl
      hf₀ μ hμ hT (by simpa only [source] using hint)
    rw [hW']
    exact h
  have hTop : H j ≤ C₁ * T.toReal * bj ^ 2 * r ^ 2 := by
    obtain ⟨Q, hQ⟩ := hpartition j le_rfl
    have hQE (c) (hc : c ∈ Q) : square c h ⊆ X \ E := by
      have hp := tiles_subset hQ hc
      exact fun x hx => Finset.mem_sdiff.mpr ⟨hRX j (hp hx),
        fun hxe => Finset.disjoint_left.mp (hRE j le_rfl) (hp hx) hxe⟩
    have hEball : E ⊆ screenBall X y r := by
      intro x hx
      obtain ⟨hxX, hd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxX, hd.trans (by linarith)⟩
    have hball' := hball t w ht' hw' β h r (N * T.toReal * bj ^ 2 * 9)
      hβ hh hhr (by positivity) X E y hEball Q (fun x : X => s x)
      (planeGen A.1 A.2) (plane_skew A) hQE hQ.disjoint (fun x => hs x)
      W (fun η => (hF.bounds η).1) hF.continuous
      (fun q q' he => hF.local_weight he)
      (fun η => ⟨f, hf, hfl, fun g _ => hfr g, hF.on_glue η⟩) μ
    have hcost (ρ : ℝ) (hρ : r ≤ ρ) (Q' : Finset (Site t w)) (hQ' : Q' ⊆ Q)
        (hQρ : Q'.biUnion (fun c => square c h) ⊆ screenBall X y ρ) :
        let D := Q'.biUnion fun c => square c h
        (h : ℝ) ^ 2 * (∫ η, minCost (fun x : X => s x / √β)
          (screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
            (source X D) (planeGen A.1 A.2)) ∂μ) ≤ N * T.toReal * bj ^ 2 * 9 * ρ ^ 2 := by
      intro D
      have hd' : Tiles D h Q' := ⟨rfl, fun c hc d hd' => hQ.disjoint c (hQ' hc) d (hQ' hd')⟩
      have hsub' : D ⊆ R j := by
        rw [← hQ.covers]
        exact Finset.biUnion_subset_biUnion_of_subset_left _ hQ'
      have hb' := tile_bound j le_rfl Q' hd' hsub'
      have hc : (D.card : ℝ) ≤ 9 * ρ ^ 2 :=
        (Nat.cast_le.mpr (Finset.card_le_card hQρ)).trans (ball_card_le X y (hr'.trans hρ))
      have hprod := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ N * T.toReal * bj * bj by positivity)
      rw [show N * T.toReal * bj * bj * (9 * ρ ^ 2) =
        N * T.toReal * bj ^ 2 * 9 * ρ ^ 2 by ring] at hprod
      exact (by simpa only [h, Nat.cast_pow] using hb' : _ ≤ _).trans hprod
    have he := top_bound hFibre hn hβ X E Q y s A W f hF μ
      (hball' (by simpa only [source] using hcost))
    unfold H
    rw [ite_eq_left le_rfl, ← hQ.covers]
    exact he.trans_eq (by dsimp [C₁]; ring)
  have hLow (i : ℕ) (hi : i < j) :
      H i ≤ C₂ * T.toReal * bj * r₀ * screenLog r₀ ((L : ℝ) ^ i) * (L : ℝ) ^ i := by
    obtain ⟨Q, hQ⟩ := hpartition i hi.le
    have hNear (x) (hx : x ∈ R i) :
        ∃ z ∈ E, siteDist x z ≤ M * L ^ i := by
      obtain ⟨z, hz, he⟩ := hRn i hi x hx
      have hc : 100 * Ct ≤ (M : ℝ) := Nat.le_ceil _
      have hm : Ct / (1 / 100) ≤ (M : ℝ) := by linarith
      have he' := he.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (L ^ i)))
      exact ⟨z, hz, by exact_mod_cast he'⟩
    have hp : L ^ i ≤ r₀ := Nat.pow_le_pow_right (by omega) (hi.le.trans hj)
    have hCard := retained_card_le (r₀ := r₀) (ell := L ^ i) hp
      M (hRX i) (hRE i hi.le) hNear
    have hTopTile := tile_bound i hi.le Q ⟨rfl, hQ.disjoint⟩ hQ.covers.le
    rw [hQ.covers] at hTopTile
    have hlow := low_bound hFibre hn hβ Cl hslow X E (R i) s (fun x => (hs x).1) hlip'
      (fun x hx z hz => (hsE x hx).1.trans (hsE z hz).1.symm)
      (show 0 < Ct * (L ^ i : ℕ) by positivity)
      (fun x hx => (hRs i hi.le x hx).2) A hA O W f hF μ
    have hM₀ := mul_le_mul_of_nonneg_left hTopTile (show 0 ≤ Cl * Ct ^ 2 by positivity)
    unfold H
    rw [ite_eq_left hi.le]
    refine hlow.trans ?_
    push_cast at hCard ⊢
    calc
      _ = (Cl * Ct ^ 2) * (((L : ℝ) ^ i) ^ 2 * (∫ η, minCost (fun x : X => s x / √β)
          (screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
            (source X (R i)) (planeGen A.1 A.2)) ∂μ)) := by ring
      _ ≤ (Cl * Ct ^ 2) * (N * T.toReal * screenLog r₀ ((L : ℝ) ^ i) * bj * (R i).card) := hM₀
      _ = (Cl * Ct ^ 2 * (N * T.toReal * screenLog r₀ ((L : ℝ) ^ i) * bj)) *
          (R i).card := by ring
      _ ≤ (Cl * Ct ^ 2 * (N * T.toReal * screenLog r₀ ((L : ℝ) ^ i) * bj)) *
          (G * r₀ * (L : ℝ) ^ i) := by
        have hb₀ := log_pos (r₀ : ℝ) ((L : ℝ) ^ i)
        exact mul_le_mul_of_nonneg_left hCard (by positivity)
      _ = _ := by unfold C₂; ring
  have hSlowSites : H (j + 1) ≤ C₃ * T.toReal * bj ^ 2 * (r₀ : ℝ) ^ 2 := by
    have hObs (x : X) (hx : x ∈ O) : s x = h := (Finset.mem_filter.mp hx).2.2
    have hse (x : Site t w) (hx : x ∈ E) : s x = ε := (hsE x hx).1
    have hslowBound := slow_bound hn hβ hh' hsmall hFibre X E s (fun x => (hs x).1) hlip'
      (fun x hx => ⟨by rw [hse x hx]; linarith, fun z hz =>
        (hsE z hz).1.trans (hsE x hx).1.symm⟩) A hA O hObs W f hF μ hμ
    have hsc : ((source X S).card : ℝ) ≤ 104976 * (r₀ : ℝ) ^ 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card_of_injOn Subtype.val
        (fun x hx => (source_mem X S x).mp hx) Subtype.val_injective.injOn)).trans
        (slow_card_le X y hr₀ hh' hε)
    have hmean : (∫ q, W q ∂μ) ≤ T.toReal * bj := by
      rw [hW']
      exact trace_mean hTrace hn hβ hL hj (hB j hj) X b hTX μ hT
    have hmean₀ : 0 ≤ ∫ q, W q ∂μ := integral_nonneg fun q => (hF.bounds q).1
    have hβ' : β ≤ K * (h : ℝ) * bj := (hd.2.1.trans
      (mul_le_mul_of_nonneg_left (log_one_le hL hj) hK.le)).trans_eq (by
        simp only [h, Nat.cast_pow, bj, r₀, mul_assoc])
    have hprod := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ' hCs.le)
        (Nat.cast_nonneg (source X S).card)) hmean hmean₀ (by positivity)
    have hprod' := mul_le_mul_of_nonneg_left hsc
      (show 0 ≤ Cs * (K * h * bj) * (T.toReal * bj) by positivity)
    have he : (h : ℝ) * H (j + 1) ≤ (h : ℝ) * (C₃ * T.toReal * bj ^ 2 * (r₀ : ℝ) ^ 2) := by
      unfold H
      rw [ite_eq_right (by omega : ¬j + 1 ≤ j)]
      exact hslowBound.trans (hprod.trans (by dsimp [C₃]; nlinarith only [hprod']))
    exact le_of_mul_le_mul_left he hh₀
  have hAss := assemble_integral (β := β) (by omega) hβ.le hFibre hL hj
    (C₂ * T.toReal * bj * r₀) (C₁ * T.toReal * bj ^ 2)
    (C₃ * T.toReal * bj ^ 2) r (by positivity) (by positivity) (by positivity) (by linarith)
    (by simpa only [h, Nat.cast_pow] using hhr) (by simpa only [r₀, Nat.cast_pow] using hrr)
    X S R hRd hSR s O A W hF.continuous.measurable (fun q => (hF.bounds q).2) μ H
    (fun _ => rfl) hLow hTop (by simpa only [r₀, Nat.cast_pow] using hSlowSites)
  refine ⟨hAss.1, hAss.2.trans ?_⟩
  have hbj' : screenLog (r₀ : ℝ) (h : ℝ) = bj := by simp [bj, h]
  rw [hbj']
  exact finish_scalar C₁ C₂ C₃ (Real.log L) T.toReal bj r₀ r hC₂ hlog
    ENNReal.toReal_nonneg (zero_le_one.trans hr') hrr

end SigmaModel
