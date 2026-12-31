module

public import SigmaModel.Proofs.Obs.EdgeMap.Paths
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Total signed path mass and the principal cancellation, L965–L970. -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

/-- The total mass of a finite sum of shifted profiles. -/
theorem translated_sum_mass {I : Type} (w : Lattice → ℝ) (hw : Summable w)
    (S : Finset I) (t : I → Lattice) :
    (∑' x : Lattice, ∑ k ∈ S, w (x+t k)) = (S.card : ℝ)*(∑' x, w x) := by
  have hs (k : I) : Summable (fun x => w (x+t k)) :=
    hw.comp_injective (Equiv.addRight (t k)).injective
  have hm (k : I) : (∑' x, w (x+t k)) = ∑' x, w x :=
    (Equiv.addRight (t k)).tsum_eq w
  rw [Summable.tsum_finsetSum (fun k _ => hs k)]
  simp only [hm, Finset.sum_const, nsmul_eq_mul]

/-- The mass of a signed segment is the signed length times the input mass. -/
theorem segment_mass (w : Lattice → ℝ) (hw : Summable w)
    (n : ℤ) (i : Fin 2) (t : Lattice) :
    (∑' x : Lattice, segment n i w (x+t)) = (n:ℝ)*(∑' x, w x) := by
  by_cases hn : 0 ≤ n
  · simp only [segment, ite_eq_left hn, add_sub_assoc]
    rw [translated_sum_mass w hw (Finset.range n.natAbs)
      (fun k => t-(Pi.single i (k:ℤ) : Lattice)), Finset.card_range]
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hn)]
  · simp only [segment, ite_eq_right hn, tsum_neg, add_assoc]
    rw [translated_sum_mass w hw (Finset.range n.natAbs)
      (fun k => t+(Pi.single i ((k:ℤ)+1) : Lattice)), Finset.card_range]
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast lt_of_not_ge hn)]
    ring

/-- The sampled weight has total mass one on the lattice. -/
theorem weight_hasSum {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    HasSum g.weight 1 := by
  have hz (x : Lattice) (hx : x ∉ g.block) : g.weight x = 0 := by
    have hi : g.index x ≠ 0 := fun h => hx ((ObsGrid.mem_block_iff_index hg.lawful x).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]
  have hs : Summable g.weight := summable_of_ne_finset_zero hz
  have h := hs.hasSum
  rw [tsum_eq_sum hz, ← Finset.sum_coe_sort, ObsEnergy.grid_weight_sum hg] at h
  exact h

/-- The signed mass of the vertical component of the preliminary map is the
vertical displacement of the coarse step. -/
theorem preMap_vertical_mass {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (i : Fin 2) :
    (∑' x : Lattice, preMap g (x,1) (0,i)) = (g.mat 1 i : ℝ) := by
  let d := g.mat *ᵥ unitStep i
  have he : (fun x => preMap g (x,1) (0,i)) =
      fun x => segment (d 1) 1 g.weight (x+(-Pi.single 0 (d 0))) := by
    funext x
    simp [preMap, pathFlow, d, sub_eq_add_neg]
  rw [he, segment_mass g.weight (weight_hasSum hg).summable,
    (weight_hasSum hg).tsum_eq, mul_one]
  congr 1
  fin_cases i <;> simp [d, StepGrid.mat, unitStep]

end SigmaModel.ObsEdgeMap
