module

public import SigmaModel.Statements.Bg.Lattice.TorusPaths
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Centered coordinates for torus paths

Common facts for `TorusPaths`, `TorusPathCounting`, `TorusPatchLift`, and
`TorusPatchTransfer` at L2830–L2834, L4016–L4020, L4121–L4124, and L4521–L4524.


-/

public section

namespace SigmaModel.Bg.PathGeometry

variable {t w : ℕ}

theorem reduce_centered (x : Site t w) : reduceSite t w (centeredSite x) = x :=
  Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)

theorem reduce_step (i : Fin 2) : reduceSite t w (latticeStep i) = step t w i := by
  fin_cases i <;> simp [reduceSite, latticeStep, step]

theorem reduce_signed (u : Fin 2 × Bool) :
    reduceSite t w (signedStep u) = if u.2 then step t w u.1 else -step t w u.1 := by
  rcases u with ⟨i, b⟩
  cases b <;> simp [signedStep, reduce_step]

theorem dist_centered (x y : Site t w) :
    siteDist x y = (centeredSite (y - x) 0).natAbs + (centeredSite (y - x) 1).natAbs := by
  simp only [siteDist, centeredSite, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.fst_sub, Prod.snd_sub]
  rw [← ZMod.natAbs_valMinAbs_neg (x.1 - y.1), ← ZMod.natAbs_valMinAbs_neg (x.2 - y.2),
    neg_sub, neg_sub]

theorem centered_cast {n : ℕ} (a : ℤ)
    (ha : n = 0 ∨ 2 * a ∈ Set.Ioc (-(n : ℤ)) n) : (a : ZMod n).valMinAbs = a := by
  rcases ha with rfl | ha
  · exact Int.cast_id
  · rcases eq_zero_or_neZero n with rfl | hn
    · exact Int.cast_id
    · rw [ZMod.valMinAbs_spec]
      exact ⟨rfl, by simpa only [mul_comm] using ha⟩

theorem centered_reduce (v : Lattice)
    (h0 : t = 0 ∨ 2 * v 0 ∈ Set.Ioc (-(t : ℤ)) t)
    (h1 : w = 0 ∨ 2 * v 1 ∈ Set.Ioc (-(w : ℤ)) w) :
    centeredSite (reduceSite t w v) = v := by
  funext i
  fin_cases i
  · exact centered_cast _ h0
  · exact centered_cast _ h1

theorem centered_reduce_small (v : Lattice) (h0 : t = 0 ∨ 2 * (v 0).natAbs < t)
    (h1 : w = 0 ∨ 2 * (v 1).natAbs < w) : centeredSite (reduceSite t w v) = v := by
  apply centered_reduce
  · rcases h0 with h | h
    · exact Or.inl h
    · right
      constructor <;> omega
  · rcases h1 with h | h
    · exact Or.inl h
    · right
      constructor <;> omega

theorem centered_mem_Ioc {n : ℕ} [NeZero n] (u : ZMod n) :
    2 * u.valMinAbs ∈ Set.Ioc (-(n : ℤ)) n := by
  simpa only [mul_comm] using u.valMinAbs_mem_Ioc

private theorem natAbs_centered_cast_le {n : ℕ} (a : ℤ) :
    (a : ZMod n).valMinAbs.natAbs ≤ a.natAbs := by
  rcases eq_zero_or_neZero n with rfl | hn
  · rfl
  · exact ZMod.natAbs_min_of_le_div_two n _ a (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)

theorem dist_le_of_reduce (x y : Site t w) (v : Lattice) (hv : reduceSite t w v = y - x) :
    siteDist x y ≤ (v 0).natAbs + (v 1).natAbs := by
  rw [dist_centered, ← hv]
  exact Nat.add_le_add (natAbs_centered_cast_le (n := t) _) (natAbs_centered_cast_le (n := w) _)

theorem dist_triangle (a b c : Site t w) : siteDist a c ≤ siteDist a b + siteDist b c := by
  have h₁ : a.1 - c.1 = (a.1 - b.1) + (b.1 - c.1) := by abel
  have h₂ : a.2 - c.2 = (a.2 - b.2) + (b.2 - c.2) := by abel
  have h₃ := (ZMod.natAbs_valMinAbs_add_le (a.1 - b.1) (b.1 - c.1)).trans
    (Int.natAbs_add_le _ _)
  have h₄ := (ZMod.natAbs_valMinAbs_add_le (a.2 - b.2) (b.2 - c.2)).trans
    (Int.natAbs_add_le _ _)
  simp only [siteDist, h₁, h₂]
  omega

theorem dist_zero_iff (a b : Site t w) : siteDist a b = 0 ↔ a = b := by
  simp [siteDist, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero, Prod.ext_iff]

theorem dist_comm (a b : Site t w) : siteDist a b = siteDist b a := by
  rw [dist_centered]
  rfl

theorem dist_step_le (e : Site t w × Fin 2) : siteDist e.1 (e.1 + step t w e.2) ≤ 1 := by
  have h : reduceSite t w (latticeStep e.2) = (e.1 + step t w e.2) - e.1 := by
    rw [add_sub_cancel_left, reduce_step]
  refine (dist_le_of_reduce _ _ _ h).trans ?_
  rcases e with ⟨x, i⟩
  fin_cases i <;> simp [latticeStep]

theorem centered_coord_small (o x : Site t w) (R : ℕ) (hx : siteDist o x ≤ R) (i : Fin 2) :
    (centeredSite (x - o) i).natAbs ≤ R := by
  rw [dist_centered] at hx
  fin_cases i
  · exact (Nat.le_add_right _ _).trans hx
  · exact (Nat.le_add_left _ _).trans hx

end SigmaModel.Bg.PathGeometry
