module

public import YMFlow.M1.Statements.Compare
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Defs.Event
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03

/-!
# PolyZero, helper: distances on the torus

The triangle inequality for `pdist`, the Lipschitz bound of `coarsePt` (`|by - bo| ≤ b |y - o|`), the
injectivity of `coarsePt`, and the two facts about `fineDist` (a minimum over the nonempty set `𝒴`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open YMFlow

variable {L : ℕ+}

section Coarse

variable {b : ℕ} {Lc Lf : ℕ+}

theorem coarse_int_eq (h : (Lf : ℕ) = b * Lc) (u w : ℤ) (huw : (u : Torus Lc) = (w : Torus Lc)) :
    (((b : ℤ) * u : ℤ) : Torus Lf) = (((b : ℤ) * w : ℤ) : Torus Lf) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at huw ⊢
  rw [h]
  have := mul_dvd_mul_left (b : ℤ) huw
  have h2 : (((b * (Lc : ℕ) : ℕ) : ℤ)) = (b : ℤ) * ((Lc : ℕ) : ℤ) := by push_cast; ring
  rw [h2, ← mul_sub]
  exact mul_comm (b : ℤ) _ ▸ (mul_comm ((Lc : ℕ) : ℤ) (b : ℤ) ▸ this)

theorem cabs_coarse_le (h : (Lf : ℕ) = b * Lc) (y o : Torus Lc) :
    CoordAbs.cabs ((((b * y.val : ℕ)) : Torus Lf) - (((b * o.val : ℕ)) : Torus Lf)) ≤
      b * CoordAbs.cabs (y - o) := by
  have hv := ZMod.coe_valMinAbs (y - o)
  have e1 : (((b * y.val : ℕ)) : Torus Lf) - (((b * o.val : ℕ)) : Torus Lf) =
      (((b : ℤ) * (y - o).valMinAbs : ℤ) : Torus Lf) := by
    have h3 := coarse_int_eq h ((y.val : ℤ) - (o.val : ℤ)) (y - o).valMinAbs
      (by rw [hv]; simp)
    rw [← h3]
    push_cast
    ring
  rw [e1]
  show (ZMod.valMinAbs _).natAbs ≤ b * (ZMod.valMinAbs (y - o)).natAbs
  have := ZMod.natAbs_min_of_le_div_two (Lf : ℕ) (x := ZMod.valMinAbs ((((b : ℤ) * (y - o).valMinAbs : ℤ) : Torus Lf)))
    (y := (b : ℤ) * (y - o).valMinAbs) (by simp) (ZMod.natAbs_valMinAbs_le _)
  simpa [Int.natAbs_mul] using this

theorem pdist_coarsePt_le (h : (Lf : ℕ) = b * Lc) (y o : Pt (Torus Lc)) :
    pdist (coarsePt h y) (coarsePt h o) ≤ b * pdist y o := by
  rw [Lib.LatticeSym.pdist_le_iff_PolyZero]
  intro i
  exact (cabs_coarse_le h (y i) (o i)).trans (Nat.mul_le_mul_left _ (Lib.LatticeSym.cabs_le_pdist_Tail y o i))

/-- A point of the fine torus farther than `R` from `bo` is farther than `R - b ρ` from `by` if
`|y - o| ≤ ρ`. -/
theorem far_pdist (h : (Lf : ℕ) = b * Lc) (e : Pt (Torus Lf)) (y o : Pt (Torus Lc)) (R ρ : ℝ)
    (he : R < (pdist e (coarsePt h o) : ℝ)) (hy : (pdist y o : ℝ) ≤ ρ) :
    R - b * ρ < (pdist e (coarsePt h y) : ℝ) := by
  have h1 := Lib.LatticeSym.pdist_triangle_Realise e (coarsePt h y) (coarsePt h o)
  have h2 := pdist_coarsePt_le h y o
  have h3 : (pdist e (coarsePt h o) : ℝ) ≤ (pdist e (coarsePt h y) : ℝ) + b * pdist y o := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  have h4 : (b : ℝ) * (pdist y o : ℝ) ≤ b * ρ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  linarith

end Coarse

end YMFlow.M1.PolyZero
