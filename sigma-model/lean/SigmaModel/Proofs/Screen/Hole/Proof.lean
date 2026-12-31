module

public import SigmaModel.Proofs.Screen.Hole.Average
public import SigmaModel.Proofs.Screen.Hole.Profile
public import SigmaModel.Proofs.Screen.HoleLabel.Closed.ScreenHoleLabelEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The annular score with a fixed hole, e.scr.hole, L5862–L5891. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Bg FormCalc ScreenHole ScreenHoleLabelEnergy ScreenPairScore

/-- The weighted scalar inverse in the complement of the hole satisfies the annular score bound. -/
theorem ScreenHole.proof : ScreenHole.Stmt := by
  classical
  intro n L hn hL K χ hK hχ
  obtain ⟨C₀,hC₀,hlabel⟩ := ScreenHoleLabelEnergy.proof n L hn hL K hK
  obtain ⟨C₁,hC₁,hprofile⟩ := weighted_profile χ hχ
  refine ⟨C₀*C₁, by positivity, ?_⟩
  intro β B J hdata t w k hJk hbox a y b j hj X r₀ h E u hb hne
    v f d hv hf A hA μ inst hμ T hT F
  have hβ : 0 < β := zero_lt_one.trans_le hdata.1
  have hL₀ : 0 < L := by omega
  have hr₀ : 0 < r₀ := pow_pos hL₀ _
  have hh : 0 < h := pow_pos hL₀ _
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhr : (h : ℝ) ≤ r₀ := by
    exact_mod_cast (show L^j ≤ L^J from Nat.pow_le_pow_right hL₀ hj)
  have hEX : E ⊆ X := Finset.filter_subset _ _
  have ht : t = 0 ∨ 3 ≤ t := hbox.2.1.imp_right ((le_max_left _ _).trans ·)
  have hw : w = 0 ∨ 3 ≤ w := hbox.2.2.imp_right ((le_max_left _ _).trans ·)
  have hu : u = 10000*(r₀ : ℝ) := by simp [u, screenProfileInner]; ring
  have huv : u ≤ v := (le_mul_of_one_le_left (by rw [hu]; positivity)
    (Real.one_le_exp (by norm_num))).trans hv
  have hmargin (x : Site t w) (hx : x ∉ X) : 10*r₀ ≤ siteDist y x := by
    have hh := hf.1 x hx
    have hh' : 10*(r₀ : ℝ) ≤ siteDist y x := by linarith
    exact_mod_cast hh'
  let W (η : Config (Site t w) n) := β * traceRatio β ((h : ℝ) / B j) b h η
  let G := screenBoxScore β X (planeGen A.1 A.2) f
  obtain ⟨P,hP,hPl,hPr,hPw⟩ := trace_potential CostSmooth.proof hn hβ
    (show 0 < (h : ℝ) / B j by have := (hdata.2.2 j hj).1; positivity)
    b h hh X E hEX hne
  obtain ⟨_,hWbounds⟩ := traceWeight_bounds (n := n) TraceRatioBounds.proof hn hβ
    hL j (hdata.2.2 j hj).1 b
  have hW : WeightData β X E W P :=
    ⟨hP,hPl,hPr,hPw, by simpa [W, h, traceWeight] using hWbounds⟩
  have hG : Continuous G := box_score_continuous β X _ f
  obtain ⟨hconst,hboundary⟩ := profile_support hχ hr₀ hv ht hw hf
  have hconst' (x : Site t w) (hx : x ∈ E) (z : Site t w) (hz : z ∈ E) :
      f x = f z := by
    have hx' : siteMaxDist y x ≤ 8*r₀ := by exact_mod_cast (Finset.mem_filter.mp hx).2
    have hz' : siteMaxDist y z ≤ 8*r₀ := by exact_mod_cast (Finset.mem_filter.mp hz).2
    exact hconst x z (by omega) (by omega)
  let H := C₀ * T.toReal * screenLog r₀ h ^ 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hd : 0 ≤ d := (hprofile t w (L^k) r₀ a y hbox hr₀ v hv f d hf
    (fun _ => 0) 0 (by norm_num) (fun _ => le_rfl) (by simp)).1
  have hbound (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/100) :
      (∫ η, screenScalarInverse β X η W G (screenSpeed h ε (1/100) E) ∂μ) ≤ H*C₁*d := by
    let s := screenSpeed h ε (1/100) E
    have hs := (ScreenSpeed.proof (1/100) (by norm_num) (by norm_num) t w ht hw
      h ε hh₁ hε hε' X E hEX).1
    have hflat (x z : Site t w) (hx : s x ≠ h) (hxz : siteDist x z ≤ 1) :=
      profile_constant_at_slow hχ hr₀ hv hhr hε hf hxz hx
    obtain ⟨he,hball,hscore⟩ := averaged_score_le hn hβ X E W P hW f s hboundary
      hconst' (fun x => (hs x).1) hflat A μ
    let V η := screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
      Finset.univ (planeGen A.1 A.2)
    let e (x : X) := ∫ η, if s x = h then s x ^ 2 *
      labelCost (fun y : X => s y / √β) (V η) x else 0 ∂μ
    have hball' (R : ℝ) (hR : 20*(r₀ : ℝ) ≤ R) :
        ∑ x ∈ Finset.univ.filter (fun x : X => x.val ∈ screenBall X y R), e x ≤ H*R^2 := by
      rw [show _ = _ from hball y R]
      exact (hlabel β B J hdata t w k hJk hbox a y b j hj hb hne hmargin A hA μ hμ
        hT ε R hε hε' hR).2
    exact hscore.trans (hprofile t w (L^k) r₀ a y hbox hr₀ v hv f d hf e H hH he hball').2
  have hfix := averaged_fix hn hβ hh₁ X E hEX W G hW.continuous
    (fun q => (hW.bounds q).1) hG (fun q q' hqq' => hW.local_weight hqq')
    μ hμ (H*C₁*d) (by positivity) hbound
  refine ⟨hfix.1, hfix.2.trans_eq ?_⟩
  dsimp [H]
  ring

end SigmaModel
