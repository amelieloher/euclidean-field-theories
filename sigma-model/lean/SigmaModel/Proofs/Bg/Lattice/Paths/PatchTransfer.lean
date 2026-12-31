module

public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.Abel

/-!
# TorusPatchTransfer

The common lift used at L3950, L4016–L4020, and L4521–L4524.

-/

public section

namespace SigmaModel.Bg

open PathGeometry

theorem TorusPatchTransfer.proof : TorusPatchTransfer.Stmt := by
  intro t w t' w' R o o' ht hw ht' hw' φ
  have small : ∀ x, siteDist o x ≤ R →
      (centeredSite (x - o) 0).natAbs ≤ R ∧ (centeredSite (x - o) 1).natAbs ≤ R :=
    fun x hx => ⟨centered_coord_small o x R hx 0, centered_coord_small o x R hx 1⟩
  have lift : ∀ x, siteDist o x ≤ R → centeredSite (φ x - o') = centeredSite (x - o) := by
    intro x hx
    obtain ⟨h0, h1⟩ := small x hx
    simp only [φ, add_sub_cancel_left]
    exact centered_reduce_small _ (by omega) (by omega)
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun x y hx hy => ?_⟩
  · rw [dist_centered, dist_centered, lift x hx]
  · rw [lift x hx, reduce_centered, add_sub_cancel]
  · obtain ⟨hx0, hx1⟩ := small x hx
    obtain ⟨hy0, hy1⟩ := small y hy
    set a := centeredSite (x - o) with ha
    set b := centeredSite (y - o) with hb
    have n0 : ((b - a) 0).natAbs ≤ 2 * R := by
      simp only [Pi.sub_apply]
      omega
    have n1 : ((b - a) 1).natAbs ≤ 2 * R := by
      simp only [Pi.sub_apply]
      omega
    have e1 : centeredSite (y - x) = b - a := by
      have : y - x = reduceSite t w (b - a) := by
        rw [map_sub, ha, hb, reduce_centered, reduce_centered]
        abel
      rw [this]
      exact centered_reduce_small _ (by omega) (by omega)
    have e2 : centeredSite (φ y - φ x) = b - a := by
      have : φ y - φ x = reduceSite t' w' (b - a) := by
        simp only [φ, ← ha, ← hb, map_sub]
        abel
      rw [this]
      exact centered_reduce_small _ (by omega) (by omega)
    exact ⟨e1, e2.trans e1.symm, by rw [dist_centered, dist_centered, e1, e2]⟩

end SigmaModel.Bg
