module

public import SigmaModel.Statements.Geom.WeightedPaths
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# FractionalProbabilityRow and finite fractional subadditivity

P2:L5713, L5732. Concavity for probability rows follows the proof
in an earlier development.
-/

public section

namespace SigmaModel

/-- A positive fractional power is subadditive on finite nonnegative sums. -/
theorem WeightedPaths.rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg hs) hp.le hp1).trans (add_le_add_right (ih hs) _)

theorem FractionalProbabilityRow.proof : FractionalProbabilityRow.Stmt := by
  intro m w hw hs p hp hp1
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hs
    · exact h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := (Real.concaveOn_rpow hp.le hp1).le_map_sum (t := Finset.univ)
    (w := fun _ : Fin m => (m : ℝ)⁻¹) (p := w) (fun _ _ => by positivity)
    (by simp [hm'.ne']) (fun i _ => hw i)
  simp only [smul_eq_mul, ← Finset.mul_sum, hs, mul_one] at h
  rw [Real.inv_rpow hm'.le, inv_mul_le_iff₀ hm'] at h
  rw [Real.rpow_sub hm', Real.rpow_one, div_eq_mul_inv]
  exact h

end SigmaModel
