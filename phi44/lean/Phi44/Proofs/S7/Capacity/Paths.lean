module

public import Phi44.Proofs.S7.Capacity.BlockGeometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paths for the weighted oscillation estimates

Paper lines 1103 and 1135–1141. Short coordinate displacements can
be traversed by unit steps while staying inside the same lifted
one-norm ball.
-/

open Matrix Finset

namespace Phi44.Proofs

private def capacityIntLength (z : Site) : ℕ := ∑ j, (z j).natAbs

private theorem capacity_intLength_cast (z : Site) : (capacityIntLength z : ℝ) = capacityOffsetSize z := by
  simp only [capacityIntLength, capacityOffsetSize, Nat.cast_sum, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast]

/-- A bound on forward unit steps in the lifted ball implies a bound
on differences of the endpoint values. -/
public theorem capacity_abs_sub_lifted_path (f : Site → ℝ) (v : Site) {B : ℝ}
    (hB : ∀ z, capacityOffsetSize z ≤ capacityOffsetSize v → ∀ k : Fin 4,
      |f (z + Pi.single k 1) - f z| ≤ B) :
    |f v - f 0| ≤ capacityOffsetSize v * B := by
  have hh (n : ℕ) : ∀ z : Site, capacityIntLength z = n → capacityIntLength z ≤ capacityIntLength v →
      |f z - f 0| ≤ (capacityIntLength z : ℝ) * B := by
    intro z hz hR
    induction n using Nat.strong_induction_on generalizing z with
    | h n ih =>
      by_cases h : z = 0
      · subst z
        simp [capacityIntLength]
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
        have hk' : z k ≠ 0 := hk
        let e : Site := Pi.single k 1
        let z' := if 0 < z k then z - e else z + e
        have hface (i : Fin 4) (hi : i ≠ k) : z' i = z i := by
          unfold z'
          split <;> simp only [e, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hi, add_zero, sub_zero]
        have hstep : (z' k).natAbs + 1 = (z k).natAbs := by
          unfold z'
          split <;> simp only [e, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] <;> omega
        have hn : capacityIntLength z' + 1 = capacityIntLength z := by
          unfold capacityIntLength
          rw [← sum_erase_add _ _ (mem_univ k), ← sum_erase_add _ _ (mem_univ k), add_assoc, hstep]
          congr 1
          exact sum_congr rfl fun i hi => by rw [hface i (ne_of_mem_erase hi)]
        have hza : capacityOffsetSize z ≤ capacityOffsetSize v := by
          rw [← capacity_intLength_cast, ← capacity_intLength_cast]
          exact_mod_cast hR
        have hza' : capacityOffsetSize z' ≤ capacityOffsetSize v := by
          rw [← capacity_intLength_cast, ← capacity_intLength_cast]
          exact_mod_cast (show capacityIntLength z' ≤ capacityIntLength v by omega)
        have hdz : |f z - f z'| ≤ B := by
          by_cases hpos : 0 < z k
          · have he : z' + e = z := by rw [show z' = z - e from ite_eq_left hpos, sub_add_cancel]
            exact (he ▸ hB z' hza' k : _)
          · have he : z' = z + e := ite_eq_right hpos
            rw [he, abs_sub_comm]
            exact hB z hza k
        have hz' := ih (capacityIntLength z') (by omega) z' rfl (by omega)
        calc
          _ ≤ |f z - f z'| + |f z' - f 0| := abs_sub_le _ _ _
          _ ≤ B + (capacityIntLength z' : ℝ) * B := add_le_add hdz hz'
          _ = _ := by rw [← hn, Nat.cast_add, Nat.cast_one]; ring
  simpa only [capacity_intLength_cast] using hh (capacityIntLength v) v rfl le_rfl

private theorem capacity_cast_length_le {N : ℕ} [NeZero N] (x : TorusSite N) (z : Site) :
    (torusDist1 (x + (fun i => (z i : ZMod N))) x : ℝ) ≤ capacityOffsetSize z := by
  rw [torusDist1_eq_l1_minLift]
  simp only [l1Site, capacityOffsetSize, Pi.add_apply, add_sub_cancel_left, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]
  exact sum_le_sum fun i _ => Nat.cast_le.mpr
    (ZMod.natAbs_min_of_le_div_two N _ (z i) (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _))

/-- A bound on unit differences in the one-norm ball about the first
point bounds the difference across the whole displacement. -/
public theorem capacity_abs_sub_torus_path {N : ℕ} [NeZero N] (f : TorusField N)
    (x y : TorusSite N) {B : ℝ}
    (hB : ∀ z, torusDist1 x z ≤ torusDist1 x y → ∀ k : Fin 4, |f (z + unitSite k) - f z| ≤ B) :
    |f y - f x| ≤ (torusDist1 x y : ℝ) * B := by
  let v := capacityDisplacement x y
  let g (u : Site) := f (x + fun j => (u j : ZMod N))
  have hg (z : Site) (hz : capacityOffsetSize z ≤ capacityOffsetSize v) (k : Fin 4) :
      |g (z + Pi.single k 1) - g z| ≤ B := by
    let w : TorusSite N := x + fun j => (z j : ZMod N)
    have hw : torusDist1 x w ≤ torusDist1 x y := by
      rw [torusDist1_symm x w, torusDist1_symm x y]
      exact_mod_cast (capacity_cast_length_le x z |>.trans (hz.trans_eq (capacity_displacement_size x y)))
    have he : x + (fun j => (((z + (Pi.single k 1 : Site)) j : ℤ) : ZMod N)) = w + unitSite k := by
      funext j
      simp only [w, Pi.add_apply, Int.cast_add, add_assoc]
      congr 2
      by_cases hj : j = k
      · subst j
        simp [unitSite]
      · simp [unitSite, Pi.single_eq_of_ne hj]
    change |f (x + _) - f w| ≤ B
    rw [he]
    exact hB w hw k
  have h := capacity_abs_sub_lifted_path g v hg
  rw [capacity_displacement_size x y, torusDist1_symm y x] at h
  have h₀ : g 0 = f x := by
    change f (x + (fun j => (((0 : Site) j : ℤ) : ZMod N))) = f x
    simp only [Pi.zero_apply, Int.cast_zero]
    rw [show (fun _ : Fin 4 => (0 : ZMod N)) = 0 by rfl, add_zero]
  have hv : g v = f y := congrArg f (capacity_displacement_add x y)
  rwa [h₀, hv] at h

end Phi44.Proofs
