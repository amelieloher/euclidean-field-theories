module

public import Phi44.Proofs.S9.Moment.Energy
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum

/-! Graph distance to the exterior in the maximum principle of Lemma 9.1. -/

public section

namespace Phi44.Proofs.Moment

theorem l1_triangle (x y z : Site) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by
    rw [← sub_add_sub_cancel (x k) (y k) (z k)]
    exact Int.natAbs_add_le _ _

private theorem exterior_nonempty (U : Finset Site) (x : Site) :
    {d | ∃ z, z ∉ U ∧ l1Dist x z = d}.Nonempty := by
  by_cases h : U.Nonempty
  · obtain ⟨m, hm⟩ := h.image (fun z => z 0)
    let L := (U.image fun z => z 0).max' ⟨m, hm⟩
    let z : Site := fun _ => L + 1
    refine ⟨l1Dist x z, z, fun hz => ?_, rfl⟩
    have hh := Finset.le_max' (U.image fun z => z 0) (z 0) (Finset.mem_image_of_mem _ hz)
    change L + 1 ≤ L at hh
    omega
  · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact ⟨l1Dist x 0, 0, by simp [he], rfl⟩

theorem distExterior_le_add (U : Finset Site) (x y : Site) :
    distToExterior U x ≤ l1Dist x y + distToExterior U y := by
  obtain ⟨z, hz, he⟩ := csInf_mem (exterior_nonempty U y)
  change l1Dist y z = distToExterior U y at he
  rw [← he]
  have hd : distToExterior U x ≤ l1Dist x z := csInf_le' ⟨z, hz, rfl⟩
  exact hd.trans (l1_triangle x y z)

theorem distExterior_eq_zero {U : Finset Site} {x : Site} (hx : x ∉ U) :
    distToExterior U x = 0 := by
  exact Nat.eq_zero_of_le_zero (csInf_le' ⟨x, hx, by simp only [l1Dist, sub_self, Int.natAbs_zero,
    Finset.sum_const_zero]⟩)

private theorem l1_dist_step (x : Site) (k : Fin 4) :
    l1Dist x (latticeStep k x) = 1 ∧ l1Dist x ((latticeStep k).symm x) = 1 := by
  have hh : ∑ j : Fin 4, (unitVec k j).natAbs = 1 := by
    simp only [unitVec, Pi.single_apply, Int.natAbs_one, Int.natAbs_zero, apply_ite Int.natAbs]
    simp
  constructor
  · simpa only [l1Dist, latticeStep, Equiv.coe_fn_mk, Pi.add_apply, sub_add_eq_sub_sub,
      sub_self, zero_sub, Int.natAbs_neg] using hh
  · simpa only [l1Dist, latticeStep, Equiv.symm_mk, Equiv.coe_fn_mk, Pi.sub_apply,
      sub_sub_cancel] using hh

theorem boundary_decay_le (U : Finset Site) (x y : Site) :
    (2⁻¹ : ℝ) ^ distToExterior U y ≤
      2 ^ l1Dist x y * (2⁻¹ : ℝ) ^ distToExterior U x := by
  have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (2⁻¹ : ℝ)) (by norm_num)
    (distExterior_le_add U x y)
  rw [pow_add, inv_pow, ← div_eq_inv_mul] at hp
  exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ l1Dist x y)).1 hp |>.trans_eq (mul_comm _ _)

theorem boundary_decay_step (U : Finset Site) (x : Site) (k : Fin 4) :
    (2⁻¹ : ℝ) ^ distToExterior U (latticeStep k x) ≤ 2 * (2⁻¹ : ℝ) ^ distToExterior U x ∧
    (2⁻¹ : ℝ) ^ distToExterior U ((latticeStep k).symm x) ≤
      2 * (2⁻¹ : ℝ) ^ distToExterior U x := by
  obtain ⟨h, h'⟩ := l1_dist_step x k
  exact ⟨by simpa only [h, pow_one] using boundary_decay_le U x (latticeStep k x),
    by simpa only [h', pow_one] using boundary_decay_le U x ((latticeStep k).symm x)⟩

end Phi44.Proofs.Moment
