module
public import SigmaModel.Statements.Compact.Kernels
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.FinCases

/-! CompactGridPartition (P2:L887–889): adjacent fine sites remain adjacent
or agree after taking the product-block index, including the periodic cut. -/

public section

namespace SigmaModel
open Compact CompactGridFacts

private theorem axis_next {g : Grid} (hg : g.Legal) (a : ZMod g.fine) :
    let y : ZMod g.coarse := axisIndex g.L g.remainder a.val
    let z : ZMod g.coarse := axisIndex g.L g.remainder (a + 1).val
    z = y ∨ z = y + 1 := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hfine : 1 < g.fine := by
    have h := hg.2.2.1
    have h₁ := hg.1
    have h₂ := hg.2.1
    nlinarith
  let : Fact (1 < g.fine) := ⟨hfine⟩
  have ha := ZMod.val_lt a
  have hb := axisIndex_lt hg ha
  have hp := axisIndex_interval (r := g.remainder) (x := a.val) hL
  have hs := start_strict (r := g.remainder) hL
  let y := axisIndex g.L g.remainder a.val
  change axisIndex g.L g.remainder (a + 1).val = (y : ZMod g.coarse) ∨
    (axisIndex g.L g.remainder (a + 1).val : ZMod g.coarse) = y + 1
  change y < g.coarse at hb
  change axisStart g.L g.remainder y ≤ a.val ∧
    a.val < axisStart g.L g.remainder (y + 1) at hp
  rw [ZMod.val_add, ZMod.val_one]
  by_cases hwrap : a.val + 1 < g.fine
  · rw [Nat.mod_eq_of_lt hwrap]
    by_cases hstay : a.val + 1 < axisStart g.L g.remainder (y + 1)
    · left
      rw [axisIndex_eq hL (by omega : axisStart g.L g.remainder y ≤ a.val + 1) hstay]
    · right
      have he : a.val + 1 = axisStart g.L g.remainder (y + 1) := by omega
      rw [axisIndex_eq hL he.ge (he ▸ hs (Nat.lt_succ_self (y + 1)))]
      push_cast
      rfl
  · right
    have he : a.val + 1 = g.fine := by omega
    have hy : y + 1 = g.coarse := by
      by_contra h
      have hlt : y + 1 < g.coarse := by omega
      have hc := hs hlt
      rw [axisStart_end hg] at hc
      omega
    rw [he, Nat.mod_self, axisIndex_eq (y := 0) hL (by simp [axisStart])
      (by simp [axisStart, hL])]
    norm_cast
    rw [hy, ZMod.natCast_self]

private theorem index_step {g : Grid} (hg : g.Legal) (x : g.X) (μ : Fin 2) :
    siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1 := by
  have h (y : g.Y) : siteDist y y ≤ 1 := by simp [siteDist]
  fin_cases μ
  · have ha := axis_next hg x.1
    dsimp only at ha
    change siteDist (g.index x) (g.index (x + (1, 0))) ≤ 1
    simp only [Grid.index, Prod.fst_add, Prod.snd_add, add_zero]
    rcases ha with ha | ha
    · rw [ha]
      exact h _
    · rw [ha]
      simpa [step] using Bg.PathGeometry.dist_step_le
        (((axisIndex g.L g.remainder x.1.val : ZMod g.coarse),
          (axisIndex g.L g.remainder x.2.val : ZMod g.coarse)), 0)
  · have ha := axis_next hg x.2
    dsimp only at ha
    change siteDist (g.index x) (g.index (x + (0, 1))) ≤ 1
    simp only [Grid.index, Prod.fst_add, Prod.snd_add, add_zero]
    rcases ha with ha | ha
    · rw [ha]
      exact h _
    · rw [ha]
      simpa [step] using Bg.PathGeometry.dist_step_le
        (((axisIndex g.L g.remainder x.1.val : ZMod g.coarse),
          (axisIndex g.L g.remainder x.2.val : ZMod g.coarse)), 1)

theorem CompactGridPartition.proof : CompactGridPartition.Stmt := by
  intro φ hφ
  obtain ⟨B, hB, hbound⟩ := Q_uniform hφ
  refine ⟨B, hB, 80, by omega, fun g hg hL => ?_⟩
  exact ⟨partition_index g hg, raw_sum_pos hφ hg (by omega), Q_sum hφ hg (by omega),
    fun Y x => ⟨Q_nonneg hφ g Y x, hbound g hg hL Y x⟩, index_step hg⟩

end SigmaModel
