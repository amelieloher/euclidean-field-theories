module

public import SigmaModel.Defs.Spin.Action
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Tactic.Positivity

/-!
# Exponential polynomial weights for SpinActionExpansion

The compensation and decay of L1063–L1072 give the incident coefficient
bounds through each site required at L3477.
-/

public section

namespace SigmaModel.SpinActionExpansion

open ObsTorus

noncomputable section

/-- Sum of the lengths of the displacements of a polynomial template. -/
@[expose] def templateRadius {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  ∑ j, (euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2))

theorem templateRadius_nonneg {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    0 ≤ templateRadius r :=
  Finset.sum_nonneg fun _ _ => add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)

private theorem sqrt_sqNorm_eq (z : Site 0 0) : Real.sqrt (sqNorm z) = euclNorm (toLattice z) :=
  rfl

private theorem exp_le_polyWeight (k : ℝ) (z : Site 0 0) :
    Real.exp (k * euclNorm (toLattice z)) ≤ polyWeight k z := by
  unfold polyWeight
  rw [sqrt_sqNorm_eq]
  exact le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ (by
    linarith [euclNorm_nonneg (toLattice z)]))

private theorem exp_templateRadius_le {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) {a k : ℝ}
    (hak : a ≤ k) :
    Real.exp (a * templateRadius r) ≤
      ∏ j, polyWeight k (r j).1 * polyWeight k (r j).2 := by
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hak (templateRadius_nonneg r))).trans ?_
  rw [templateRadius, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => Real.exp_nonneg _) (fun j _ => ?_)
  rw [mul_add, Real.exp_add]
  exact mul_le_mul (exp_le_polyWeight _ _) (exp_le_polyWeight _ _)
    (Real.exp_nonneg _) ((Real.exp_nonneg _).trans (exp_le_polyWeight _ _))

theorem poly_incident_weight_sum {a : PolyCoef} {σpoly : ℕ → ℕ → ℝ} {C : ℝ}
    (hc : CoefBound a σpoly C) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {k : ℝ} (hk : k ≤ σpoly p.1 p.2) (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
    ∑ r ∈ S, |a p.1 p.2 r| * Real.exp (k * templateRadius r) ≤ C := by
  refine (Finset.sum_le_sum fun r _ => ?_).trans ((hc p hp).2 S)
  refine mul_le_mul_of_nonneg_left ((exp_templateRadius_le r hk).trans ?_) (abs_nonneg _)
  exact le_add_of_nonneg_right (by split_ifs <;> positivity)

theorem compensation_weight_sum {a : PolyCoef} {σpoly : ℕ → ℕ → ℝ} {C : ℝ}
    (hc : CoefBound a σpoly C) {p : ℕ × ℕ} (hp : p ∈ polyOrders) (hdeg : p.2 = 1)
    (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
    ∑ r ∈ S, |a p.1 p.2 r| * (∑ i, |dispInner (r i).1 (r i).2|) ≤ C := by
  refine (Finset.sum_le_sum fun r _ => ?_).trans ((hc p hp).2 S)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [ite_eq_left hdeg]
  have hσ : 0 ≤ σpoly p.1 p.2 := (hc p hp).1.le
  have hpw : 1 ≤ polyWeight (σpoly p.1 p.2) (1, 0) :=
    (Real.one_le_exp (mul_nonneg hσ (euclNorm_nonneg _))).trans (exp_le_polyWeight _ _)
  refine (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (one_le_pow₀ hpw)).trans (le_add_of_nonneg_left ?_)
  apply Finset.prod_nonneg
  intro i _
  unfold polyWeight
  positivity

end

end SigmaModel.SpinActionExpansion
