module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Proofs.Tilt.PathTranslates.Shift
public import SigmaModel.Proofs.Tilt.PathTranslates.Torus

/-!
# The level translations of an anchor (P2:L5565–5569), for `TiltPathTranslates`

The translation by `L^(J-k) d` of the sites of level `k` of the reference grid, for a site `d`
of the terminal grid: it is additive and injective in `d`, moves the placed sites of one anchor
to those of another, and on the two grids of a step it is the pair of a block translation and
the fine translation over it.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel.TiltPathTranslates

noncomputable section

variable {s : Schedule} {hs : s.Valid}

theorem sideAt_eq_mul (s : Schedule) (i : ℕ) :
    s.sideAt true i = s.L^(s.J-i) * s.sideAt true ((Fin.last s.J : Fin (s.J+1)) : ℕ) := by
  simp only [Schedule.sideAt, ite_true, referenceSide, Fin.val_last, Nat.sub_self, pow_zero,
    mul_one]
  rw [mul_comm]

/-- The translation `d ↦ L^(J-k) d` from the terminal grid to the grid of level `k`. -/
def levelShift (s : Schedule) (k : Fin (s.J+1)) :
    s.LevelSite true (Fin.last s.J) →+ s.LevelSite true k :=
  (scaleHom _ (s.L^(s.J-k.val)) (s.sideAt true k) (sideAt_eq_mul s k.val)).prodMap
    (scaleHom _ (s.L^(s.J-k.val)) (s.sideAt true k) (sideAt_eq_mul s k.val))

theorem levelShift_injective (hs : s.Valid) (k : Fin (s.J+1)) :
    Function.Injective (levelShift s k) := by
  have := s.levelNeZero hs true (Fin.last s.J)
  have hL : 0 < s.L^(s.J-k.val) := pow_pos (by have := hs.2.1; omega) _
  exact Prod.map_injective.mpr
    ⟨scaleHom_injective (sideAt_eq_mul s k.val) hL, scaleHom_injective (sideAt_eq_mul s k.val) hL⟩

theorem placed_eq_add (hs : s.Valid) (k : Fin (s.J+1)) (x₀ x : s.LevelSite true (Fin.last s.J))
    (a : Site 0 0) :
    (placed s.L (s.J-k.val) x₀ a : s.LevelSite true k) + levelShift s k (x - x₀) =
      placed s.L (s.J-k.val) x a := by
  have := s.levelNeZero hs true (Fin.last s.J)
  have key : ∀ u v : ZMod (s.sideAt true ((Fin.last s.J : Fin (s.J+1)) : ℕ)),
      ((s.L^(s.J-k.val) * u.val : ℕ) : ZMod (s.sideAt true k)) +
          scaleHom _ (s.L^(s.J-k.val)) (s.sideAt true k) (sideAt_eq_mul s k.val) (v - u) =
        ((s.L^(s.J-k.val) * v.val : ℕ) : ZMod (s.sideAt true k)) := by
    intro u v
    rw [← scaleHom_apply (sideAt_eq_mul s k.val), ← scaleHom_apply (sideAt_eq_mul s k.val),
      ← map_add, add_sub_cancel]
  refine Prod.ext ?_ ?_
  · exact (add_right_comm _ _ _).trans (congrArg (· + _) (key x₀.1 x.1))
  · exact (add_right_comm _ _ _).trans (congrArg (· + _) (key x₀.2 x.2))

/-- The fine translation of a step lies over its block translation. -/
theorem fine_levelShift (hs : s.Valid) (l : Fin s.J) (d : s.LevelSite true (Fin.last s.J)) :
    let a : (s.grid hs true l).Y := atCoarse (fun k => levelShift s k d) l
    (((s.L * a.1.val : ℕ) : ZMod (s.grid hs true l).fine),
        ((s.L * a.2.val : ℕ) : ZMod (s.grid hs true l).fine)) =
      (atFine (fun k => levelShift s k d) l : (s.grid hs true l).X) := by
  have := s.levelNeZero hs true (Fin.last s.J)
  have hL : 0 < s.L := by have := hs.2.1; omega
  have key : ∀ u : ZMod (s.sideAt true ((Fin.last s.J : Fin (s.J+1)) : ℕ)),
      ((s.L * (scaleHom _ (s.L^(s.J-l.succ.val)) (s.sideAt true l.succ.val)
          (sideAt_eq_mul s _) u).val : ℕ) : ZMod (s.sideAt true l.castSucc.val)) =
        scaleHom _ (s.L^(s.J-l.castSucc.val)) (s.sideAt true l.castSucc.val)
          (sideAt_eq_mul s _) u := by
    intro u
    have h : s.J - l.castSucc.val = s.J - l.succ.val + 1 := by
      have := l.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [val_scaleHom _ (pow_pos hL _), scaleHom_apply, h, pow_succ', mul_assoc]
  exact Prod.ext (key d.1) (key d.2)

end

end SigmaModel.TiltPathTranslates
