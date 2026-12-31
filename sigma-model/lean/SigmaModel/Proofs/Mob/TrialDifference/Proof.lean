module

public import SigmaModel.Proofs.Mob.TrialDifference.Telescope
public import SigmaModel.Proofs.Mob.TrialDifference.Scales
public import SigmaModel.Proofs.Mob.TrialDifference.Budget

/-!
# MobTrialProjectedDifference

The dyadic profile telescope and conditional subdivision in l.mob.trials/iii,
L5541–L5549. The level-zero profile has no averaging error.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace MobTrialDifference

open FormCalc Real

private theorem summed_bound (hComplex : Bg.FormComplexify.Stmt)
    {n R L J k : ℕ} [NeZero R] (hn : 3 ≤ n) (hL : 2 ≤ L) (hk : k ≤ J) (hd : L ^ J ∣ R)
    {β r p C₁ Ctrace Cwave G : ℝ} (hβ : 0 < β) (hr : 0 < r) (hp : 1 ≤ p)
    (hC₁ : 0 < C₁) (hCt : 0 ≤ Ctrace) (hCw : 0 < Cwave) (hG : 1 ≤ G)
    (hgeom : ∑ l ∈ Finset.range k, (L : ℝ) ^ l * (1 + ((k-l : ℕ) : ℝ)) ≤
      G * (L : ℝ) ^ k)
    (B : ℕ → ℝ) (hB : 1 < B J)
    (hrem : ∀ l ≤ J, IsRemaining n β ((L : ℝ) ^ l) (B l))
    (hBk : B k ≤ Cwave * B J)
    (hsize : 0 < k → (L : ℝ) ^ k ≤ r / B J ^ 2)
    (hmom : ∀ l < k, ∀ c : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ l * (B l) ^ (-(1 : ℝ))) c (L ^ l))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal ((B l / β) * (1 + Ctrace)))
    (a : Site R R) (b : Site R R → ℂ)
    (hb : MobProfileBound (square a (L ^ J)) r C₁ ((L : ℝ) ^ J) b) :
    let d := ((n : ℝ) - 2) * log L / (2 * π - 1)
    let C := 1 + ((n : ℝ) - 1) * (1 + Ctrace) * (Cwave + d)
    MobExteriorBound (n := n) β (square a (L ^ J)) p
      ((4 * C₁ * L * C * G) * (B J) ^ (-2 : ℝ))
      (fun η E =>
        ‖mobTrialProjected β (B J / β) (square a (L ^ J)) η
            (mobTrialRotation (mobRightDir a (L ^ J) η)) b -
          mobTrialProjected β (B J / β) (square a (L ^ J)) η
            (mobTrialRotation (mobRightDir a (L ^ J) η))
            (fun x => ((costCellOf a (L ^ k) x).card : ℂ)⁻¹ *
              ∑ y ∈ costCellOf a (L ^ k) x, b y)‖ ≤ E) := by
  let t := B J / β
  let T (l : ℕ) := B l / β * (1 + Ctrace)
  let D (l : ℕ) := 4 * C₁ * (L : ℝ) ^ (l+1) / r * (1 + ((n : ℝ) - 1) * T l / t)
  let d := ((n : ℝ) - 2) * log L / (2 * π - 1)
  let C := 1 + ((n : ℝ) - 1) * (1 + Ctrace) * (Cwave + d)
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 ≤ (n : ℝ) - 1 := by linarith
  have hd₀ : 0 ≤ d := div_nonneg (mul_nonneg (by linarith) (log_nonneg hL'))
    (by linarith [pi_gt_three])
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht : 0 < t := div_pos (zero_lt_one.trans hB) hβ
  have hmon (l : ℕ) (hl : l ≤ J) : B J ≤ B l :=
    CostLabelOne.remaining_le hn (hrem l hl) (hrem J le_rfl)
      (pow_le_pow_right₀ hL' hl)
  have hBl (l : ℕ) (hl : l ≤ J) : 0 < B l := (zero_lt_one.trans hB).trans_le (hmon l hl)
  have hT (l : ℕ) (hl : l < k) : 0 ≤ T l :=
    mul_nonneg (div_nonneg (hBl l (hl.le.trans hk)).le hβ.le) (by positivity)
  have hD (l : ℕ) (hl : l < k) : 0 ≤ D l := by
    have := hT l hl
    dsimp only [D]
    positivity
  have hstep (l : ℕ) (hl : l < k) :=
    one_level hComplex hn hL (hl.trans_le hk) hd hβ ht
      (show 0 < (L : ℝ) ^ l * (B l) ^ (-(1 : ℝ)) by
        have := hBl l (hl.le.trans hk)
        positivity)
      hp (hT l hl) hC₁ hr a b hb (hmom l hl)
  obtain ⟨F, hm, hOut, hLp, ha⟩ := profile_telescope β t p hp a b D hD hstep
  refine ⟨F, hm, hOut, hLp.trans (ENNReal.ofReal_le_ofReal ?_), ha⟩
  apply budget_sum hL hC₁.le hC (zero_le_one.trans hG) hr hB.le hgeom hsize D
  intro l hl
  have hratio := lag_ratio hn hL hl.le hB.le (hmon k hk) hCw.le hBk
    (hrem k hk) (hrem l (hl.le.trans hk))
  change B l / B J ≤ (Cwave + d) * (1 + ((k-l : ℕ) : ℝ)) at hratio
  have hEq : T l / t = (B l / B J) * (1 + Ctrace) := by
    dsimp [T, t]
    field_simp
  have hlag : 0 ≤ ((k-l : ℕ) : ℝ) := by positivity
  have hineq : 1 + ((n : ℝ) - 1) * T l / t ≤ C * (1 + ((k-l : ℕ) : ℝ)) := by
    rw [mul_div_assoc, hEq]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ 1 + Ctrace)) hn₁
    dsimp [C]
    nlinarith
  exact mul_le_mul_of_nonneg_left hineq (by positivity)

end MobTrialDifference

open MobTrialDifference FormCalc Real

theorem MobTrialProjectedDifference.proof_of (hTrace : CostTraceRate.Stmt)
    (hWave : MobWaveScales.Stmt) (hComplex : Bg.FormComplexify.Stmt) :
    MobTrialProjectedDifference.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hst
  obtain ⟨L₀, hL₀, htrace⟩ := hTrace n hn
  refine ⟨max 3 L₀, le_max_left _ _, ?_⟩
  intro L _ hL hdy K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := hL₀.trans ((le_max_right _ _).trans hL)
  obtain ⟨H₀, hH₀, htrace⟩ := htrace L ((le_max_right _ _).trans hL) hdy
  refine ⟨max 2 H₀, le_max_left _ _, ?_⟩
  intro H hH m hm ρ hρ
  refine ⟨1, zero_lt_one, ?_⟩
  intro c₀ hc₀ gap hg α hrad D₂ hD₂ C₁ p hC₁ hp
  obtain ⟨Ct, Bt, hCt, hBt, htrace⟩ :=
    htrace H ((le_max_right _ _).trans hH) p 1 hp le_rfl
  obtain ⟨Cw, Bw, hCw, hBw, hw⟩ :=
    window_bounds hWave hn hL₂ ((le_max_left _ _).trans hH) hm hg hD₂ 1 zero_lt_one
  obtain ⟨G, hG, hgeom⟩ := CostLiftOne.geometric_lag_sum 1
  obtain ⟨hα₀, Ca, hCa, hrad⟩ := hrad
  obtain ⟨_, Pr, _, hPr, hrad⟩ := hrad 2 le_rfl
  let d := ((n : ℝ) - 2) * log L / (2 * π - 1)
  let C := 1 + ((n : ℝ) - 1) * (1 + Ct) * (Cw + d)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hd₀ : 0 ≤ d := div_nonneg (mul_nonneg (by linarith) (log_nonneg hL'))
    (by linarith [pi_gt_three])
  have hn₁ : 0 ≤ (n : ℝ) - 1 := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨4 * C₁ * L * C * G, Pr, by positivity, hPr, ?_⟩
  intro Pper hPper
  obtain ⟨Br, hBr, hrad⟩ := hrad Pper hPper
  let Bmin := max (max (max Bt Bw) Br) (Ca + 2)
  have hmin : 1 < Bmin := hBw.trans_le
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨Bmin, hmin, ?_⟩
  intro β b B Y s hsetup R _ r Bᵣ J i k hwin hbig
  have hβ : 0 < β := (zero_lt_two.trans_le hsetup.h_large).trans_le hsetup.beta_ge
  have hwin' := hwin
  obtain ⟨hR, hr, hBJ, _, _, _, _, hki, hiJ, hrect⟩ := hwin'
  have hkJ := hki.trans hiJ
  have hJ : J ≤ gridTop n L H β := hrect.1
  have hrem (l : ℕ) (hl : l ≤ gridTop n L H β) :
      IsRemaining n β ((L : ℝ) ^ l) (B l) := (hsetup.strength l hl).2.1
  have hmon (l : ℕ) (hl : l ≤ J) : B J ≤ B l :=
    CostLabelOne.remaining_le hn (hrem l (hl.trans hJ)) (hrem J hJ)
      (pow_le_pow_right₀ hL' hl)
  have hBw' : Bw ≤ B J := ((le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))).trans hbig
  have ⟨hgap, hsize, hBk⟩ := hw β r Bᵣ Pper B R J i k hsetup.beta_ge hrem
    (by assumption) hBw'
  have hBrad : Br ≤ B J := ((le_max_right _ _).trans (le_max_left _ _)).trans hbig
  have hgap' : k = 0 ∨ gap * log (B k) ≤ ((J-k : ℕ) : ℝ) := hgap.imp_right
    (fun he => he.trans (by exact_mod_cast Nat.sub_le_sub_right hiJ k))
  have hα := (hrad β b B Y hsetup R J k hkJ hBrad hrect hgap').1
  have hCa' : Ca + 2 ≤ B k := ((le_max_right _ _).trans hbig).trans (hmon k hkJ)
  have hBkpos : 0 < B k := (zero_lt_one.trans hBJ).trans_le (hmon k hkJ)
  have hαpos : 0 < α β k := by
    have hlt : Ca / B k < 1 := (div_lt_one hBkpos).mpr (by linarith)
    linarith [(abs_le.mp hα).1]
  refine ⟨hαpos, ?_⟩
  have hd : L ^ J ∣ R := (pow_dvd_pow L hJ).trans
    ((dvd_mul_left _ _).trans hR.2.2)
  have hBt' : Bt ≤ B J := ((le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))).trans hbig
  have hmom (l : ℕ) (hl : l < k) (a : Site R R) :
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ l * B l ^ (-(1 : ℝ))) a (L ^ l))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal ((B l / β) * (1 + Ct)) := by
    have hlJ : l ≤ J := hl.le.trans hkJ
    have hBl : 1 < B l := hBJ.trans_le (hmon l hlJ)
    have hBl₀ : 0 < B l := zero_lt_one.trans hBl
    have hv : 0 < L ^ l := pow_pos (by omega) _
    have hradpos : 0 < (L : ℝ) ^ l * B l ^ (-(1 : ℝ)) := by positivity
    have htr := htrace β hsetup.beta_ge l (hlJ.trans hJ) (B l)
      (hrem l (hlJ.trans hJ)) (hBt'.trans (hmon l hlJ)) R hR.1
      ((pow_dvd_pow L hlJ).trans hd) a
    have htr' := trace_ratio_moment hn hv hβ hBl₀ hradpos
      (by linarith : 1 ≤ p) (by positivity : 0 ≤ Ct * B l ^ (-(1 / 3 : ℝ))) a htr
    refine htr'.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact mul_le_of_le_one_right hCt (rpow_le_one_of_one_le_of_nonpos hBl.le (by norm_num))
  intro a Q b' c' hb hc kind hkind
  have he : kind = MobTrialEstimate.projectedDifference := hkind
  subst kind
  exact summed_bound hComplex hn hL₂ hkJ hd hβ (zero_lt_one.trans_le hr.1)
    (by linarith) hC₁ hCt hCw hG (by simpa only [pow_one] using hgeom L k hL₂)
    B hBJ (fun l hl => hrem l (hl.trans hJ)) hBk hsize hmom a b' hb

end SigmaModel
