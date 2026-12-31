module

public import SigmaModel.Statements.Screen.Entry
public import SigmaModel.Statements.Screen.Sparse
public import SigmaModel.Statements.Screen.Decay
public import SigmaModel.Statements.Stable.Positivity
public import SigmaModel.Statements.Loc.Rectangle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Assembly of t.scr.decay
L6123–L6129 and L6131–L6191. Named inputs give the small-volume data,
the bound on separated bad vertices, the chain bound and positivity.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

theorem screenDecay_assembly
    (entry : ScreenEntry.Stmt) (pressure : LocPressureExists.Stmt)
    (spacing : ScreenSpacingThreshold.Stmt) (bad : ScreenBadProbability.Stmt)
    (atGrid : ScreenDecayAtGrid.Stmt) (torus : RotorTorusLaw.Stmt)
    (positive : RotorCorrelationNonnegative.Stmt) : ScreenDecay.Stmt := by
  intro n hn
  obtain ⟨L₀, hL₀, hentry⟩ := entry n hn
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL hdyadic
  have hLtwo : 2 ≤ L := le_trans hL₀ hL
  have hLpos : 0 < L := by omega
  obtain ⟨H₀, hH₀, hentry⟩ := hentry L hL hdyadic
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH
  obtain ⟨j₀, c₀, K, β₀, hcommon⟩ := hentry H hH
  have hK := hcommon.2.1
  have hβ₀ := hcommon.2.2.1
  have hentry := hcommon.2.2.2
  obtain ⟨ε, hε, hspacing⟩ := spacing L hLtwo hdyadic
  obtain ⟨D, hD, hbad⟩ := bad n L hn hLtwo hdyadic K ε hK hε
  obtain ⟨k, A₀, hA₀, hδ, hδsmall, hgeometry⟩ := hspacing D hD
  obtain ⟨C, c, hC, hc, hgrid⟩ := atGrid n hn
  let Z : ℝ := (L : ℝ) ^ k * K
  have hZ : 0 < Z := by dsimp [Z]; positivity
  refine ⟨j₀, A₀, C, c / Z, β₀, hA₀, hC, div_pos hc hZ, hβ₀, ⟨c₀, K, hcommon⟩, ?_⟩
  intro β hβ
  have hβpos : 0 < β := by linarith
  obtain ⟨hj₀, _, hr₀, hexcess, B, hdata, htrace⟩ := hentry β hβ
  refine ⟨hj₀, ?_⟩
  let r₀ := screenBase n L j₀ H β
  have hr₀pos : 0 < r₀ := Nat.pow_pos hLpos
  let R := 2 * screenWidth r₀
  have hR : NeZero R := ⟨by dsimp [R, screenWidth]; omega⟩
  obtain ⟨p, hp⟩ := pressure n hn β hβpos
  obtain ⟨hsize, hperiods⟩ := hgeometry r₀ hr₀pos
  dsimp only
  intro a b t w _ _ ha hb ht hw x y
  obtain ⟨hRt, hRw, a', b', hlegal⟩ := hperiods a b ha hb
  rw [← ht] at hRt hlegal
  rw [← hw] at hRw hlegal
  let S := screenSpacing L k r₀
  obtain ⟨hS, ha', hb', hat, hbw⟩ := hlegal
  let _ : NeZero a' := ⟨by omega⟩
  let _ : NeZero b' := ⟨by omega⟩
  have ht₃ : 3 ≤ t := by
    calc
      3 ≤ a' := by omega
      _ = a' * 1 := by simp
      _ ≤ a' * S := Nat.mul_le_mul_left _ (by omega)
      _ = t := hat.symm
  have hw₃ : 3 ≤ w := by
    calc
      3 ≤ b' := by omega
      _ = b' * 1 := by simp
      _ ≤ b' * S := Nat.mul_le_mul_left _ (by omega)
      _ = w := hbw.symm
  have hlegal : ScreeningTorus a' b' S t w := ⟨hS, ha', hb', hat, hbw⟩
  obtain ⟨hferro, hlaw⟩ := torus n (by omega) t w ht₃ hw₃ β hβpos.le
  have hnonneg := positive n (by omega) (Site t w) _ hferro x y
  unfold SpinGraph.correlation at hnonneg
  rw [hlaw] at hnonneg
  refine ⟨hnonneg, ?_⟩
  let _ := isProbabilityMeasure_torusLaw (n := n) (by omega) β t w
  obtain ⟨η⟩ := nonempty_of_isProbabilityMeasure (torusLaw β t w n)
  have hbadAt := @hbad β p B (gridTop n L H β - j₀) k hdata hp hR
    (@hexcess p hR hp) (@htrace hR) hsize a' b' t w
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
    hRt hRw hlegal 0 η
  have hupper := hgrid a' b' t w S hlegal β ε _ hβpos hε hδ hδsmall 0 η hbadAt x y
  have hSpos : 0 < (S : ℝ) := by exact_mod_cast hS
  have hrβ : 0 < rBeta n β := Real.exp_pos _
  have hSle : (S : ℝ) ≤ Z * rBeta n β := by
    calc
      (S : ℝ) = (L : ℝ) ^ k * r₀ := by simp [S, screenSpacing]
      _ ≤ (L : ℝ) ^ k * (K * rBeta n β) := mul_le_mul_of_nonneg_left hr₀ (by positivity)
      _ = Z * rBeta n β := by ring
  have harg : -c * (siteDist x y : ℝ) / S ≤ -(c / Z) * (siteDist x y : ℝ) / rBeta n β := by
    calc
      -c * (siteDist x y : ℝ) / S = -(c * (siteDist x y : ℝ) / S) := by ring
      _ ≤ -(c * (siteDist x y : ℝ) / (Z * rBeta n β)) :=
        neg_le_neg (div_le_div_of_nonneg_left (by positivity) hSpos hSle)
      _ = -(c / Z) * (siteDist x y : ℝ) / rBeta n β := by
        field_simp [ne_of_gt hZ, ne_of_gt hrβ]
  exact (le_abs_self _).trans (hupper.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr harg) hC.le))

end SigmaModel
