module
public import SigmaModel.Statements.Compact.Kernels
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Compact.GridFacts.Weights
import Mathlib.Tactic.FinCases

/-! CompactLiftGrid, P2:L2360–2379. Repeat the entire fine period on the plane;
the lifted row is supported in the copy of that period containing its coarse site. -/

public section

namespace SigmaModel
open Compact CompactGridFacts

private theorem liftAxis_period (g : Grid) (x a : ℤ) :
    g.liftAxis (x + g.fine * a) = g.liftAxis x + g.coarse * a := by
  have hf : (g.fine : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne g.fine)
  rw [Grid.liftAxis, Int.add_mul_ediv_left _ _ hf, Int.add_mul_emod_self_left,
    Grid.liftAxis]
  ring

private theorem liftIndex_period (g : Grid) (x a : Lattice) :
    g.liftIndex (x + g.fine • a) = g.liftIndex x + g.coarse • a := by
  funext j
  change g.liftAxis (x j + (g.fine : ℤ) * a j) =
    g.liftAxis (x j) + (g.coarse : ℤ) * a j
  exact liftAxis_period g (x j) (a j)

private theorem residue_lt (g : Grid) (x : ℤ) : (x % (g.fine : ℤ)).toNat < g.fine := by
  have hf : (0 : ℤ) < g.fine := by exact_mod_cast (NeZero.pos g.fine)
  have h₁ := Int.emod_nonneg x hf.ne'
  have h₂ := Int.emod_lt_of_pos x hf
  omega

private theorem liftAxis_div {g : Grid} (hg : g.Legal) (x : ℤ) :
    g.liftAxis x / (g.coarse : ℤ) = x / (g.fine : ℤ) := by
  have h := axisIndex_lt hg (residue_lt g x)
  have hc : (g.coarse : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne g.coarse)
  have hz : (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat : ℤ) /
      (g.coarse : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast h)
  rw [Grid.liftAxis, mul_comm (x / (g.fine : ℤ)), Int.mul_add_ediv_left _ _ hc, hz,
    add_zero]

private theorem liftAxis_val (g : Grid) (z : ZMod g.fine) (k : ℤ) :
    g.liftAxis ((z.val : ℤ) + g.fine * k) =
      k * g.coarse + axisIndex g.L g.remainder z.val := by
  rw [liftAxis_period, Grid.liftAxis,
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt z),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt z),
    Int.toNat_natCast]
  ring

private def periodSite (g : Grid) (Y : Lattice) (z : g.X) : Lattice :=
  fun j => (if j = 0 then z.1.val else z.2.val : ℕ) +
    (g.fine : ℤ) * (Y j / (g.coarse : ℤ))

private theorem periodSite_cast (g : Grid) (Y : Lattice) (z : g.X) :
    (((periodSite g Y z 0 : ℤ) : ZMod g.fine),
      ((periodSite g Y z 1 : ℤ) : ZMod g.fine)) = z := by
  apply Prod.ext
  · simp [periodSite]
  · simp [periodSite]

private theorem periodSite_injective (g : Grid) (Y : Lattice) :
    Function.Injective (periodSite g Y) := by
  intro z w he
  rw [← periodSite_cast g Y z, ← periodSite_cast g Y w, he]

private theorem liftAxis_eq_iff {g : Grid} (hg : g.Legal) (Y : ℤ) (z : ZMod g.fine) :
    g.liftAxis ((z.val : ℤ) + g.fine * (Y / (g.coarse : ℤ))) = Y ↔
      (axisIndex g.L g.remainder z.val : ZMod g.coarse) = (Y : ZMod g.coarse) := by
  have h := axisIndex_lt hg (ZMod.val_lt z)
  rw [liftAxis_val]
  have hY := Int.ediv_mul_add_emod Y (g.coarse : ℤ)
  constructor
  · intro he
    have he' : (axisIndex g.L g.remainder z.val : ℤ) = Y % (g.coarse : ℤ) := by omega
    have hv := ZMod.val_intCast (n := g.coarse) Y
    have hn : axisIndex g.L g.remainder z.val = (Y : ZMod g.coarse).val := by omega
    rw [hn, ZMod.natCast_zmod_val]
  · intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt h] at hv
    have hmod := ZMod.val_intCast (n := g.coarse) Y
    omega

private theorem liftIndex_eq_iff {g : Grid} (hg : g.Legal) (Y : Lattice) (z : g.X) :
    g.liftIndex (periodSite g Y z) = Y ↔
      g.index z = ((Y 0 : ZMod g.coarse), (Y 1 : ZMod g.coarse)) := by
  rw [funext_iff, Prod.ext_iff]
  constructor
  · intro h
    exact ⟨(liftAxis_eq_iff hg (Y 0) z.1).1 (by simpa [Grid.liftIndex, periodSite] using h 0),
      (liftAxis_eq_iff hg (Y 1) z.2).1 (by simpa [Grid.liftIndex, periodSite] using h 1)⟩
  · intro h j
    fin_cases j
    · exact (liftAxis_eq_iff hg (Y 0) z.1).2 h.1
    · exact (liftAxis_eq_iff hg (Y 1) z.2).2 h.2

private theorem block_in_range {g : Grid} (hg : g.Legal) {Y x : Lattice}
    (hx : g.liftIndex x = Y) : x ∈ Set.range (periodSite g Y) := by
  refine ⟨((x 0 : ZMod g.fine), (x 1 : ZMod g.fine)), ?_⟩
  have H (j : Fin 2) :
      ((x j : ZMod g.fine).val : ℤ) + (g.fine : ℤ) * (Y j / (g.coarse : ℤ)) = x j := by
    have he : g.liftAxis (x j) = Y j := congrFun hx j
    rw [← he, liftAxis_div hg, ZMod.val_intCast]
    linarith [Int.ediv_mul_add_emod (x j) (g.fine : ℤ)]
  funext j
  fin_cases j
  · simpa [periodSite] using H 0
  · simpa [periodSite] using H 1

private theorem row_lift_eq {g : Grid} (hg : g.Legal) (φ : ℝ → ℝ) (Y : Lattice)
    (z : g.X) :
    g.liftQ φ Y (periodSite g Y z) =
      g.Q φ ((Y 0 : ZMod g.coarse), (Y 1 : ZMod g.coarse)) z := by
  by_cases h : g.index z = ((Y 0 : ZMod g.coarse), (Y 1 : ZMod g.coarse))
  · rw [Grid.liftQ, ite_eq_left ((liftIndex_eq_iff hg Y z).2 h), periodSite_cast]
  · rw [Grid.liftQ, ite_eq_right (fun he => h ((liftIndex_eq_iff hg Y z).1 he))]
    simp [Grid.Q, Grid.raw, h]

private theorem lift_row {g : Grid} (hg : g.Legal) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (hL : 10 ≤ g.L) (Y : Lattice) :
    (Function.support (g.liftQ φ Y)).Finite ∧ HasSum (g.liftQ φ Y) 1 := by
  have hz (x : Lattice) (hx : x ∉ Set.range (periodSite g Y)) : g.liftQ φ Y x = 0 := by
    have h : g.liftIndex x ≠ Y := fun he => hx (block_in_range hg he)
    simp [Grid.liftQ, h]
  refine ⟨(Set.finite_range _).subset (Function.support_subset_iff.mpr
    (fun x hx => by by_contra hn; exact hx (hz x hn))), ?_⟩
  apply ((periodSite_injective g Y).hasSum_iff hz).1
  have he : g.liftQ φ Y ∘ periodSite g Y =
      g.Q φ ((Y 0 : ZMod g.coarse), (Y 1 : ZMod g.coarse)) := funext (row_lift_eq hg φ Y)
  rw [he, ← Q_sum hφ hg hL ((Y 0 : ZMod g.coarse), (Y 1 : ZMod g.coarse))]
  exact hasSum_fintype _

theorem CompactLiftGrid.proof : CompactLiftGrid.Stmt := by
  intro φ hφ g hg hL
  refine ⟨liftIndex_period g, lift_row hg hφ hL, fun x Y => ?_⟩
  unfold Grid.liftQ
  split
  · exact Q_nonneg hφ g _ _
  · exact le_rfl

end SigmaModel
