module
public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-! Grid coordinates for folding the precision and identifying equal grids,
P2:L2355–2360, L2406–2408, L2998–3006. -/

public section

namespace SigmaModel.PredFinite
open Compact SigmaModel.Pred
open scoped Matrix

theorem axis_lt {g : Grid} (hg : g.Legal) {x : ℕ} (hx : x < g.fine) :
    axisIndex g.L g.remainder x < g.coarse := by
  obtain ⟨_, hL, hle, _, hr⟩ := hg
  have hp : 0 < g.L := by omega
  unfold axisIndex
  split_ifs with h
  · exact (Nat.div_lt_of_lt_mul h).trans_le hr
  · apply (Nat.div_lt_iff_lt_mul hp).2
    have hf : g.fine = g.L * g.coarse + g.remainder := by
      unfold Grid.remainder
      omega
    rw [mul_comm]
    have hh : g.remainder ≤ x := by
      have := Nat.mul_le_mul_right g.remainder (show 1 ≤ g.L+1 by omega)
      simp only [one_mul] at this
      omega
    omega

theorem liftAxis_decompose (g : Grid) (hg : g.Legal) (x : ℤ) :
    g.liftAxis x / (g.coarse : ℤ) = x / (g.fine : ℤ) ∧
    g.liftAxis x % (g.coarse : ℤ) =
      (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat : ℤ) := by
  have hc : (0 : ℤ) < g.coarse := by have := hg.1; exact_mod_cast (by omega : 0 < g.coarse)
  have hf : (0 : ℤ) < g.fine := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne _))
  have hx : (x % (g.fine : ℤ)).toNat < g.fine := by
    have := Int.emod_lt_of_pos x hf
    omega
  have hi := axis_lt hg hx
  have hi' : (axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat : ℤ) < g.coarse :=
    by exact_mod_cast hi
  unfold Grid.liftAxis
  rw [mul_comm, add_comm]
  constructor
  · rw [Int.add_mul_ediv_left _ _ hc.ne', Int.ediv_eq_zero_of_lt (by positivity) hi', zero_add]
  · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hi']


theorem liftAxis_shift (g : Grid) (a z : ℤ) :
    g.liftAxis (a + (g.fine : ℤ) * z) = g.liftAxis a + (g.coarse : ℤ) * z := by
  unfold Grid.liftAxis
  rw [Int.add_mul_ediv_left _ _ (by exact_mod_cast NeZero.ne g.fine),
    Int.add_mul_emod_self_left]
  ring

theorem liftIndex_shift (g : Grid) (x z : Lattice) :
    g.liftIndex (x + g.fine • z) = g.liftIndex x + g.coarse • z := by
  funext j
  simpa [Grid.liftIndex, Pi.smul_apply, nsmul_eq_mul] using liftAxis_shift g (x j) (z j)

theorem liftIndex_proj (g : Grid) (hg : g.Legal) (x : Lattice) :
    (Periods.square g.coarse g.coarse).proj (g.liftIndex x) =
      g.index ((Periods.square g.fine g.fine).proj x) := by
  have h (t : ℤ) :
      (g.liftAxis t : ZMod g.coarse) =
        (axisIndex g.L g.remainder (t : ZMod g.fine).val : ZMod g.coarse) := by
    have he := (liftAxis_decompose g hg t).2
    apply ZMod.val_injective
    have eq₁ := ZMod.val_intCast (n := g.coarse) (g.liftAxis t)
    have eq₂ := ZMod.val_intCast (n := g.fine) t
    have hn : (t % (g.fine : ℤ)).toNat = (t : ZMod g.fine).val := by omega
    rw [hn] at he
    rw [he] at eq₁
    rw [ZMod.val_natCast_of_lt (axis_lt hg (ZMod.val_lt (t : ZMod g.fine)))]
    exact_mod_cast eq₁
  exact Prod.ext (h (x 0)) (h (x 1))

theorem square_proj_nsmul (R : ℕ) (z : Lattice) :
    (Periods.square R R).proj (R • z) = 0 := by
  change (((R • z) 0 : ZMod R), ((R • z) 1 : ZMod R)) = 0
  simp [Pi.smul_apply]

theorem liftQ_shift (g : Grid) (φ : ℝ → ℝ) (x Y z : Lattice) :
    g.liftQ φ (Y + g.coarse • z) (x + g.fine • z) = g.liftQ φ Y x := by

  have hR := square_proj_nsmul g.fine z
  have hS := square_proj_nsmul g.coarse z
  have hx : (Periods.square g.fine g.fine).proj (x + g.fine • z) =
      (Periods.square g.fine g.fine).proj x := by rw [map_add, hR, add_zero]
  have hy : (Periods.square g.coarse g.coarse).proj (Y + g.coarse • z) =
      (Periods.square g.coarse g.coarse).proj Y := by rw [map_add, hS, add_zero]
  change (if g.liftIndex (x + g.fine • z) = Y + g.coarse • z then
      g.Q φ ((Periods.square g.coarse g.coarse).proj (Y + g.coarse • z))
        ((Periods.square g.fine g.fine).proj (x + g.fine • z)) else 0) =
    if g.liftIndex x = Y then g.Q φ ((Periods.square g.coarse g.coarse).proj Y)
      ((Periods.square g.fine g.fine).proj x) else 0
  simp only [liftIndex_shift, add_left_inj, hy, hx]

theorem liftA_periodic {g : Grid} {φ : ℝ → ℝ} {K : Lattice → Lattice → ℝ}
    (hK : PlanePeriodic g K) : PlanePeriodic g (g.liftA φ K) := by
  intro x y z
  simp only [Grid.liftA, hK x y z, liftIndex_shift, add_left_inj, liftQ_shift]

theorem square_proj_eq_iff (R : ℕ) (x y : Lattice) :
    (Periods.square R R).proj x = (Periods.square R R).proj y ↔
      ∃ z : Lattice, y = x + R • z := by
  constructor
  · intro h
    have hz : (Periods.square R R).proj (y - x) = 0 := by rw [map_sub, h, sub_self]
    have h₀ : (((y-x) 0 : ℤ) : ZMod R) = 0 := congrArg Prod.fst hz
    have h₁ : (((y-x) 1 : ℤ) : ZMod R) = 0 := congrArg Prod.snd hz
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    refine ⟨![a,b], ?_⟩
    funext j
    fin_cases j
    · simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] using
        (sub_eq_iff_eq_add.mp ha).trans (add_comm _ _)
    · simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] using
        (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)
  · rintro ⟨z,rfl⟩
    rw [map_add, square_proj_nsmul, add_zero]

theorem same_block_fibre {g : Grid} (hg : g.Legal) (x : Lattice) (v : g.X)
    (hv : g.index v = g.index ((Periods.square g.fine g.fine).proj x)) :
    ∃! y : Lattice, (Periods.square g.fine g.fine).proj y = v ∧
      g.liftIndex y = g.liftIndex x := by
  let T := Periods.square g.fine g.fine
  let U := Periods.square g.coarse g.coarse
  let y₀ := T.lift v
  have hY : U.proj (g.liftIndex y₀) = U.proj (g.liftIndex x) := by
    rw [liftIndex_proj g hg, liftIndex_proj g hg, T.proj_lift]
    exact hv
  obtain ⟨z,hz⟩ := (square_proj_eq_iff g.coarse _ _).mp hY
  let y := y₀ + g.fine • z
  have hy₁ : T.proj y = v := by
    change T.proj (T.lift v + g.fine • z) = v
    rw [map_add, T.proj_lift, show T.proj (g.fine • z) = 0 from square_proj_nsmul _ _, add_zero]
  have hy₂ : g.liftIndex y = g.liftIndex x := by
    change g.liftIndex (y₀ + g.fine • z) = g.liftIndex x
    rw [liftIndex_shift, ← hz]
  refine ⟨y, ⟨hy₁,hy₂⟩, ?_⟩
  intro w hw
  have he : T.proj y = T.proj w := hy₁.trans hw.1.symm
  obtain ⟨a,ha⟩ := (square_proj_eq_iff g.fine _ _).mp he
  have hz' : g.coarse • a = (0 : Lattice) := by
    have ht := hw.2.trans hy₂.symm
    rw [ha, liftIndex_shift, add_eq_left] at ht
    exact ht
  have ha₀ : a = 0 := by
    funext j
    have h := congrFun hz' j
    change (g.coarse : ℤ) * a j = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast NeZero.ne g.coarse)
  simp [ha, ha₀]

end SigmaModel.PredFinite

