module

public import YMFlow.M1.Defs.Event
public import Mathlib.Data.ZMod.ValMinAbs
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03

/-!
# Kcompare, helper: the cube of the event around `e₁`

Points within distance `R` of `o` lie in the cube `{o + z : |z| ≤ R}`; links whose base point is
within `R - 1` are links of the cube, so a link outside the cube is at distance at least `R - 1`
from `o`; the centres `{e₁, e₂}` are admissible.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

variable {L : ℕ+}

theorem cabs_unit_le (j α : Dir) : CoordAbs.cabs ((unit j : Pt (Torus L)) α) ≤ 1 := by
  unfold unit
  rw [Pi.single_apply]
  split_ifs
  · show (ZMod.valMinAbs (1 : ZMod (L : ℕ))).natAbs ≤ 1
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
  · show (ZMod.valMinAbs (0 : ZMod (L : ℕ))).natAbs ≤ 1
    simp

theorem pdist_tgt_le (e : Link (Torus L)) (o : Pt (Torus L)) : pdist e.tgt o ≤ pdist e.1 o + 1 := by
  have h1 : pdist e.tgt e.1 ≤ 1 := by
    rw [Lib.LatticeSym.pdist_le_iff_PolyZero]
    intro α
    have : e.tgt α - e.1 α = (unit e.2 : Pt (Torus L)) α := by
      simp only [Link.tgt, Pi.add_apply]; ring
    rw [this]
    exact cabs_unit_le e.2 α
  have := Lib.LatticeSym.pdist_triangle_Realise e.tgt e.1 o
  omega

theorem linkOfCube_of_pdist {e : Link (Torus L)} {o : Pt (Torus L)} {R : ℕ} (h : pdist e.1 o + 1 ≤ R) :
    LinkOfCubeT o R e :=
  ⟨Lib.LatticeSym.inCube_of_pdist (by omega), Lib.LatticeSym.inCube_of_pdist ((pdist_tgt_le e o).trans h)⟩

/-- A link outside the cube is far from its centre. -/
theorem far_of_not_cube {o : Pt (Torus L)} {R : ℕ} {e₁ g : Link (Torus L)} (he₁ : e₁.1 = o)
    (hg : ¬ LinkOfCubeT o R g) : (R : ℝ) - 1 ≤ (ldist e₁ g : ℝ) := by
  unfold ldist
  rw [he₁, Lib.LatticeSym.pdist_comm]
  by_contra hc
  push Not at hc
  have : pdist g.1 o + 1 ≤ R := by
    have : (pdist g.1 o : ℝ) + 1 < R := by linarith
    exact_mod_cast this.le
  exact hg (linkOfCube_of_pdist this)

end YMFlow.M1.Kcompare
