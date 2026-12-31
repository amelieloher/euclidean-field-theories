module

public import SigmaModel.Defs.Drift.Map
import SigmaModel.Proofs.Drift.FiniteSide.SquareWeights
import SigmaModel.Proofs.Lift.FlatCost.PolySupport
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Labels and absolute coefficient weights, L2182–L2192

At a translated term the origin and all numbered occurrences retain their
relative labels. The coefficient weights bound twice the total displacement.
-/

public section

namespace SigmaModel.DriftMapMatching

open DriftFiniteSide

noncomputable section

/-- Slots of a local polynomial term, including the origin. -/
abbrev EnergySlots (k : ℕ) := Option (Fin k × Bool)

@[expose] def polyLabels {k : ℕ} (g : Bool × Bool × Bool)
    (r : Fin k → Site 0 0 × Site 0 0) : EnergySlots k → Lattice
  | none => 0
  | some (i,false) => toLattice (sqMap g (r i).1)
  | some (i,true) => toLattice (sqMap g (r i).2)

@[expose] def compensationLabels : EnergySlots 2 → Lattice
  | none => 0
  | some (i,false) => unitStep i
  | some (i,true) => -unitStep i

@[expose] def kineticLabels (z : Lattice) : Fin 2 → Lattice := ![0,z]

@[expose] def totalLength {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) : ℝ :=
  ∑ i, (euclNorm (toLattice (r i).1) + euclNorm (toLattice (r i).2))

private theorem label_length {k : ℕ} (g : Bool × Bool × Bool)
    (r : Fin k → Site 0 0 × Site 0 0) (i : EnergySlots k) :
    euclNorm (polyLabels g r i) ≤ totalLength r := by
  cases i with
  | none =>
    simp only [polyLabels, show euclNorm (0 : Lattice) = 0 by simp [euclNorm], totalLength]
    exact Finset.sum_nonneg fun _ _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  | some p =>
    rcases p with ⟨i,b⟩
    have h₁ := Finset.single_le_sum (f := fun j =>
      euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2))
      (fun _ _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ i)
    cases b
    · simp only [polyLabels, sqMap_preserves_norm]
      exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h₁
    · simp only [polyLabels, sqMap_preserves_norm]
      exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h₁

theorem polyLabels_distance {k : ℕ} (g : Bool × Bool × Bool)
    (r : Fin k → Site 0 0 × Site 0 0) (i j : EnergySlots k) :
    euclNorm (polyLabels g r j-polyLabels g r i) ≤ 2 * totalLength r := by
  have ht := ObsTorus.euclNorm_add_le (polyLabels g r j) (-polyLabels g r i)
  rw [ObsTorus.euclNorm_neg] at ht
  exact (by simpa only [sub_eq_add_neg] using ht : _ ≤ _).trans (by
    linarith [label_length g r i,label_length g r j])

theorem coefficient_length_summable {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {h : ℝ} (hr : 2*h ≤ σ p.1 p.2) :
    Summable (fun r => |a p.1 p.2 r| * Real.exp (2*h * totalLength r)) := by
  obtain ⟨hσ,hs⟩ := ha p hp
  refine summable_of_sum_le (c := K) (fun _ => by positivity) fun s => ?_
  refine (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans (hs s)
  refine le_trans ?_ (le_add_of_nonneg_right (show 0 ≤
    if p.2 = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1,0)^2
    else 0 by split_ifs <;> positivity))
  unfold totalLength
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro i _
  rw [mul_add, Real.exp_add]
  apply mul_le_mul
  · unfold polyWeight
    rw [← LiftFlat.euclNorm_displacement]
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _))).trans ?_
    exact le_mul_of_one_le_left (Real.exp_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (ObsTorus.euclNorm_nonneg (toLattice (r i).1))))
  · unfold polyWeight
    rw [← LiftFlat.euclNorm_displacement]
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _))).trans ?_
    exact le_mul_of_one_le_left (Real.exp_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (ObsTorus.euclNorm_nonneg (toLattice (r i).2))))
  · positivity
  · unfold polyWeight
    positivity

end
end SigmaModel.DriftMapMatching

