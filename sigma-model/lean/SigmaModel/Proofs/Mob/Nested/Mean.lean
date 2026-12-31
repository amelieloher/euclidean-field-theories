module

public import SigmaModel.Statements.Mob.Cells
public import SigmaModel.Proofs.Mob.Nested.CellSums
public import SigmaModel.Proofs.Screen.PairScore.Geometry
import Mathlib.Tactic.FieldSimp

/-! MobMeanNested, the exact cell averaging formula at L5152–L5156 and L5261. -/

public section

namespace SigmaModel

open MobNested

theorem MobMeanNested.proof : MobMeanNested.Stmt := by
  intro n t w s d hs hd ht hw a u v hu hv q
  have hs' : s ≤ s * d := Nat.le_mul_of_pos_right s hd
  have ht' := ht.imp id (hs'.trans ·)
  have hw' := hw.imp id (hs'.trans ·)
  unfold mobAverage mobMean
  simp_rw [ScreenPairScore.square_card ht' hw', ScreenPairScore.square_card ht hw,
    square_sum _ ht' hw', square_sum _ ht hw, Nat.cast_pow,
    ← Finset.smul_sum, smul_smul]
  rw [nested_sum (s := s) (d := d) a (fun z => (q z : Amb n))]
  congr 1
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

end SigmaModel
