module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite path contributions to TorusPathRouting

A leg contributes its edge weight once. Summing over targets and then over
positive edges gives the same total as summing along all paths at L4044–L4048
and L4151–L4156.
-/

public section

open scoped BigOperators

namespace SigmaModel.Bg.PathRouting

open PathGeometry

variable {t w : ℕ}

private theorem bond_distances (x y : Site t w)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    let e := pathBond x y j
    (siteDist x e.1 = j ∧ siteDist x (e.1 + step t w e.2) = (j : ℕ) + 1) ∨
      (siteDist x e.1 = (j : ℕ) + 1 ∧ siteDist x (e.1 + step t w e.2) = j) := by
  have h := bond_vertices x y j
  dsimp only at h
  have hj := dist_vertex x y j.isLt.le
  have hs := dist_vertex x y (Nat.succ_le_of_lt j.isLt)
  dsimp only
  split at h
  · exact Or.inl ⟨h.1 ▸ hj, h.2 ▸ hs⟩
  · exact Or.inr ⟨h.1 ▸ hs, h.2 ▸ hj⟩

theorem multiplicity_le_one (x y : Site t w) (e : Site t w × Fin 2) :
    pathMultiplicity x y e ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have haD := bond_distances x y a
  have hbD := bond_distances x y b
  dsimp only at haD hbD
  rw [ha'] at haD
  rw [hb'] at hbD
  apply Fin.ext
  rcases haD with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbD with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

theorem base_dist_le_of_multiplicity (x y : Site t w) (e : Site t w × Fin 2)
    (h : pathMultiplicity x y e ≠ 0) : siteDist x e.1 ≤ siteDist x y := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  have hj' := (Finset.mem_filter.mp hj).2
  have hd := bond_distances x y j
  dsimp only at hd
  rw [hj'] at hd
  rw [← path_length x y]
  rcases hd with ⟨he, _⟩ | ⟨he, _⟩
  · exact he.le.trans j.isLt.le
  · exact he.le.trans (Nat.succ_le_of_lt j.isLt)

private theorem hasSum_multiplicity (x y : Site t w) (G : Site t w × Fin 2 → ℝ) :
    HasSum (fun e => (pathMultiplicity x y e : ℝ) * G e)
      (∑ j, G (pathBond x y j)) := by
  classical
  have hsingle (j : Fin (coordinatePath (centeredSite (y - x))).length) :
      HasSum (fun e => if pathBond x y j = e then G e else 0) (G (pathBond x y j)) := by
    simpa only [ite_true] using
      (hasSum_single (f := fun e => if pathBond x y j = e then G e else 0)
        (pathBond x y j) (fun _ he => ite_eq_right he.symm))
  convert hasSum_sum (s := Finset.univ) (fun j _ => hsingle j) using 1
  funext e
  simp only [pathMultiplicity, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp

theorem route_totals (x : Site t w) (W : Site t w → ℝ) (G : Site t w × Fin 2 → ℝ)
    (hW : ∀ y, 0 ≤ W y) (hG : ∀ e, 0 ≤ G e)
    (h : Summable (fun y => W y * ∑ j, G (pathBond x y j))) :
    let J := fun e => ∑' y, W y * (pathMultiplicity x y e : ℝ)
    Summable (fun e => J e * G e) ∧
      (∑' e, J e * G e) = ∑' y, W y * ∑ j, G (pathBond x y j) := by
  intro J
  let F : Site t w × (Site t w × Fin 2) → ℝ :=
    fun p => (W p.1 * (pathMultiplicity x p.1 p.2 : ℝ)) * G p.2
  have hF : 0 ≤ F := fun p => mul_nonneg (mul_nonneg (hW _) (Nat.cast_nonneg _)) (hG _)
  have hrow (y : Site t w) : HasSum (fun e => F (y, e))
      (W y * ∑ j, G (pathBond x y j)) := by
    simpa only [F, mul_assoc] using (hasSum_multiplicity x y G).mul_left (W y)
  have hsum : Summable F := (summable_prod_of_nonneg hF).2
    ⟨fun y => (hrow y).summable, h.congr fun y => (hrow y).tsum_eq.symm⟩
  have hswap : Summable (fun p : (Site t w × Fin 2) × Site t w => F p.swap) :=
    hsum.prod_symm
  have hcol (e : Site t w × Fin 2) : (∑' y, F (y, e)) = J e * G e := by
    exact tsum_mul_right (f := fun y => W y * (pathMultiplicity x y e : ℝ)) (a := G e)
  refine ⟨?_, ?_⟩
  · have hcs : Summable (fun e => ∑' y, F (y, e)) :=
      ((summable_prod_of_nonneg (fun p => hF p.swap)).mp hswap).2
    exact hcs.congr hcol
  · calc
      (∑' e, J e * G e) = ∑' e, ∑' y, F (y, e) := tsum_congr fun e => (hcol e).symm
      _ = ∑' y, ∑' e, F (y, e) := hsum.tsum_comm
      _ = _ := tsum_congr fun y => (hrow y).tsum_eq

end SigmaModel.Bg.PathRouting
