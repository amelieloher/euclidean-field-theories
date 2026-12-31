module

public import SigmaModel.Proofs.Lift.ProductError.Finish
public import SigmaModel.Proofs.Lift.ProductError.ScoreOffsets
public import SigmaModel.Proofs.Lift.ProductError.Control

/-! LiftProductError, L4244–L4246 and L4289. Use an even moment, the offset
estimates at all lower orders, the copy row bound and the gradient growth at four
times the even moment. -/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace SigmaModel

open LiftProductError

theorem LiftProductError.proof_of (hGrad : LiftProductGradient.Stmt)
    (hGradient : LiftGradient.Stmt) (hSmooth : LiftOneSmooth.Stmt)
    (hOneError : LiftOneError.Stmt) (hOffset : LiftOffsetBound.Stmt) :
    LiftProductError.Stmt := by
  classical
  intro n hn φ A F hφ
  obtain ⟨Lg, grad⟩ := hGrad n hn φ A F hφ
  obtain ⟨Lu, control⟩ := controls hGradient hSmooth n hn φ A F
  obtain ⟨Le, offsets⟩ := score_offsets hOneError hOffset n hn φ A F hφ
  let L₀ := max 3 (max Lg (max Lu Le))
  refine ⟨L₀, ?_⟩
  intro L _ hL hL₀ hdy K C_L σ d c C hreg hσ hc hC P Dlog H M₀ hP hH hM₀ p a hp ha
  have hL3 : 3 ≤ L := by dsimp [L₀] at hL₀; omega
  have hLg : Lg ≤ L := by dsimp [L₀] at hL₀; omega
  have hLu : Lu ≤ L := by dsimp [L₀] at hL₀; omega
  have hLe : Le ≤ L := by dsimp [L₀] at hL₀; omega
  obtain ⟨m, hm⟩ := exists_nat_ge p
  let r := 2 * (m+1)
  have hrp : p ≤ (r : ℝ) := by dsimp [r]; push_cast; linarith
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hr2 : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hre : Even r := ⟨m+1, by dsimp [r]; omega⟩
  obtain ⟨G, hG, grad⟩ := grad L hL hLg hdy K C_L σ d c C hreg hσ hc hC
    P Dlog H M₀ hP hH hM₀ (4*(r:ℝ)) (by linarith) (by intro h; cases h)
  obtain ⟨ρ, H₀, hρ, hρ', hH₀, control⟩ := control L hL hLu K C_L σ d c C hreg hσ hc hC
  obtain ⟨Cm, hCm, finish⟩ := finish_error n r hn hr hre
  let Dpow := (r:ℝ)*(a+G)
  obtain ⟨M, J₀, q, hM, hq, offsets⟩ := offsets L hL hLe hdy K C_L σ d c C hreg hσ hc hC
    P Dlog H M₀ hP hH hM₀ r (Dpow+1) hr (by dsimp [Dpow]; positivity)
  refine ⟨M, J₀, q, hM, hq, ?_⟩
  intro Jorder hJorder Cjet Cscore hCscore
  obtain ⟨Pg, hPg, grad⟩ := grad Jorder Cjet
  obtain ⟨W, Po, hW, hPo, offsets⟩ := offsets Jorder hJorder Cjet Cscore hCscore
  obtain ⟨u, control⟩ := control Jorder Cjet
  let T := 1 + 2 * H₀ / (1-ρ)
  have hT : 0 < T := by dsimp [T]; positivity
  let Kerror := Cm * (T+4*G) * (2:ℝ)^(a+G)
  let P₀ := max 2 (max Pg Po)
  refine ⟨Kerror, P₀, by dsimp [Kerror]; positivity,
    (show (0:ℝ) < 2 by norm_num).trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  have hP2 : 2 ≤ Pper := (le_max_left _ _).trans hPper
  have hPge : Pg ≤ Pper := (le_max_left ..).trans ((le_max_right ..).trans hPper)
  have hPoe : Po ≤ Pper := (le_max_right ..).trans ((le_max_right ..).trans hPper)
  obtain ⟨Bg, hBg, grad⟩ := grad Pper hPge
  obtain ⟨Bo, hBo, offsets⟩ := offsets Pper hPoe
  let U := max u W
  obtain ⟨Bsc, hBsc, sc⟩ := scales hn hL3 (φ := φ) hM₀ hP2 U
  let B₀ := max Bg (max Bo Bsc)
  refine ⟨B₀, hBg.trans_le (le_max_left _ _), ?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hform hbase hfree hist hB D family X μ hscore
  have hmJ := hist.2.2.2.2.1
  have hcomp := hist.2.1.compatible
  have hcomp' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by rw [← hreg.2.1]; exact hcomp
  have hsc := sc hH hist.2.1.le hmJ hist.1 hcomp'
    (show LocMargin L s.N m₀ (t 0) (w 0) (B m₀) Pper from
      ⟨_, (hist.2.2.2.2.2.1.choose_spec).2⟩)
    ((le_max_right ..).trans ((le_max_right ..).trans hB))
  have hsteps (j : ℕ) (hj : j < J) : (K.grid j).IsRegular A ∧ 0 < b j :=
    ⟨by rw [hreg.2.1]; exact hreg.1, zero_lt_one.trans_le (hsc.positive j hj.le)⟩
  have hcontrol := control X J m₀ b B β U κ Cfree D (le_max_left _ _)
    hmJ hcomp hsteps hsc family
  intro i k hik hk α
  have hi : i.val < m₀ := hik.trans_le hk
  have hof := offsets s β b B Y κ Cfree J m₀ t w hform hbase hfree hist
    ((le_max_left ..).trans ((le_max_right ..).trans hB))
    D family hscore i hi (hsc.positive i i.isLt.le)
  let e := @Pi.single (LiftLabel (X.Grp k) n) (fun _ => ℝ) _
    (@instDecidableEqProd _ _ (Classical.decEq _) inferInstance) α 1
  have he : Pi.single α (1:ℝ) = e :=
    congrArg (fun h => @Pi.single (LiftLabel (X.Grp k) n) (fun _ => ℝ) _ h α 1)
      (Subsingleton.elim _ _)
  have hg := (grad s β b B Y κ Cfree J m₀ t w hform hbase hfree hist
    ((le_max_left ..).trans hB) D family k hk e).2 (i.val+1) (by omega)
  have hfinish := finish X K.grid (fun _ => ordinaryGrid φ L) A b B β D p a G ρ H₀ U W
    hrp ha hG hρ hρ' hH₀
    (le_max_right _ _) hmJ hcomp hsteps hsc hcontrol.smooth hcontrol.major
    i k hik hk α (hcontrol.zeros i hi) hof hg
  dsimp only
  rw [he]
  exact hfinish

end SigmaModel


