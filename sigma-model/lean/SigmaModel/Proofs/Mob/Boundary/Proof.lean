module

public import SigmaModel.Statements.Mob.Response
public import SigmaModel.Proofs.Mob.Boundary.Exterior
public import SigmaModel.Proofs.Mob.Boundary.Scales

/-!
# MobBoundaryCost

t.mob/i, L5578–L5592. We use the localization bound at L5773–L5808, the
child trace bound at L5142 and the tile cover at the wave scales. This gives
the strip estimate without choosing child residuals in a common Hilbert space.
-/

public section

namespace SigmaModel

open MeasureTheory MobBoundary FormCalc
open scoped ENNReal

theorem MobBoundaryCost.proof_of (htrace : CostTraceRate.Stmt)
    (hwaves : MobWaveScales.Stmt) : MobBoundaryCost.Stmt := by
  classical
  unfold MobBoundaryCost.Stmt MobLocalWaveStatement
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₀, hL₀, htrace⟩ := htrace n hn
  obtain ⟨Cext, hCext, hExt⟩ := strip_exterior_bound n hn
  refine ⟨max 3 L₀, le_max_left _ _, ?_⟩
  intro L _ hL hdy K A σ hA hreg κ C₀ O ε P D M₀ hP hM
  have hL₂ : 2 ≤ L := hL₀.trans ((le_max_right _ _).trans hL)
  obtain ⟨H₀, hH₀, htrace⟩ := htrace L ((le_max_right _ _).trans hL) hdy
  refine ⟨max 2 H₀, le_max_left _ _, ?_⟩
  intro H hH m hm ζ hζ
  have hH₂ : 2 ≤ H := (le_max_left _ _).trans hH
  obtain ⟨Ctr, Btr, hCtr, hBtr, hTr⟩ :=
    htrace H ((le_max_right _ _).trans hH) 2 1 le_rfl le_rfl
  obtain ⟨Csc, Bsc, hCsc, hBsc, hSc⟩ := boundary_scales hwaves hn hL₂ hH₂ hm 1 zero_lt_one
  let C := Cext * (1 + Ctr) * Csc ^ 2
  refine ⟨C, 1, by positivity, zero_lt_one, fun Pper _ => ?_⟩
  refine ⟨max Bsc Btr, hBsc.trans_le (le_max_left _ _), ?_⟩
  intro β b B Y scales hsetup R _ hperiod r Br hremain J hBJ hwindow a k
  let j := ⌊Real.logb L r⌋₊
  have hJ : J ≤ gridTop n L H β := hwindow.1
  have hβH : H ≤ β := hsetup.beta_ge
  have hβ : 0 < β := (by linarith : 0 < H).trans_le hβH
  have hrem (i : ℕ) (hi : i ≤ gridTop n L H β) :
      IsRemaining n β ((L : ℝ) ^ i) (B i) := (hsetup.strength i hi).2.1
  obtain ⟨hjJ, hjr, _, hh, hhv, hh₀h, hBcomp, hBupper, hratio⟩ :=
    hSc β r Br B R hβH hperiod hremain hrem ((le_max_left _ _).trans hBJ) hJ
  have hjN : j ≤ gridTop n L H β := hjJ.trans hJ
  have hR : 3 ≤ R := hperiod.1
  have hdJ : L ^ J ∣ R := (pow_dvd_pow L hJ).trans
    ((dvd_mul_left (L ^ gridTop n L H β) m).trans hperiod.2.2)
  have hdj : L ^ j ∣ R := (pow_dvd_pow L hjJ).trans hdJ
  have hBJ' : 1 < B J := hBsc.trans_le ((le_max_left _ _).trans hBJ)
  have hBj : 1 < B j := hBJ'.trans_le hBcomp
  let h := r * mobEpsilon (B J)
  let h₀ := (L : ℝ) ^ j / B j
  let t := B J / β
  let Ktrace := B j / β * (1 + Ctr)
  let s := L ^ J
  let Q := square a s
  have ht : 0 < t := div_pos (zero_lt_one.trans hBJ') hβ
  have hh₀ : 0 < h₀ := by dsimp [h₀]; positivity
  have hKtrace : 0 ≤ Ktrace := by dsimp [Ktrace]; positivity
  have hεj : 0 ≤ mobEpsilon (B j) ∧ mobEpsilon (B j) ≤ 1 := by
    unfold mobEpsilon
    exact ⟨Real.rpow_nonneg (zero_lt_one.trans hBj).le _,
      Real.rpow_le_one_of_one_le_of_nonpos hBj.le (by norm_num)⟩
  have hnorm (c : Site R R) :
      eLpNorm (traceRatio (n := n) β h₀ c (L ^ j)) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal Ktrace := by
    have htr := hTr β hβH j hjN (B j) (hrem j hjN)
      (((le_max_right _ _).trans hBJ).trans hBcomp) R hR hdj c
    have he : TraceBound (n := n) β (B j) c (L ^ j) h₀ 2 (Ctr * mobEpsilon (B j)) := by
      simpa [h₀, mobEpsilon, Real.rpow_neg_one, div_eq_mul_inv] using htr
    have hm := square_trace_moment hn hβ (pow_pos (by omega) _) c
      (zero_lt_one.trans hBj) hh₀ (mul_nonneg hCtr hεj.1) he
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold Ktrace
    gcongr
    exact mul_le_of_le_one_right hCtr hεj.2
  obtain ⟨E, hE, hEext, hEnorm, hEae⟩ := hExt R hR L J j hL₂ hjJ hdJ β r h h₀ t
    hβ hh₀ hh₀h hhv hjr ht Ktrace hKtrace hnorm a
  refine ⟨E, hE, hEext, hEnorm.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have hcomp : Ktrace / t ≤ Csc * (1 + Ctr) := by
      unfold Ktrace t
      apply (div_le_iff₀ (div_pos (zero_lt_one.trans hBJ') hβ)).mpr
      have h := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hBupper hβ.le) (show 0 ≤ 1 + Ctr by linarith)
      convert h using 1
      ring
    have hs : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s from pow_pos (by omega) _)
    have hr : 0 < r := zero_lt_one.trans_le hremain.1
    have hratio' : r / (s : ℝ) ≤ Csc * mobEpsilon (B J) := by simpa [s] using hratio
    calc
      Cext * (Ktrace / t) * (r / (s : ℝ)) ≤
          Cext * (Csc * (1 + Ctr)) * (Csc * mobEpsilon (B J)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcomp hCext.le) hratio'
          (div_nonneg hr.le hs.le) (by positivity)
      _ = C * mobEpsilon (B J) := by unfold C; ring
  · filter_upwards [hEae] with η hη
    refine ⟨hη.1, ?_⟩
    let e := mobRightDir a s η
    have he : ‖e‖ ≤ 1 := meanDir_norm_le _ _
    exact hη.2 (mobTrialRotation e) (mobTrialRotation_skew e) (mobTrialRotation_entry e he)

end SigmaModel
