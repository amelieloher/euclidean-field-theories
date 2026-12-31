module

public import SigmaModel.Proofs.Step.Taylor.PolyGather
public import SigmaModel.Proofs.Step.Taylor.PolyScale
public import SigmaModel.Proofs.Step.Taylor.PolyBudget
public import SigmaModel.Proofs.Exp.SquareTangent.Jets

/-! Exact identification of the gathered nominal polynomial with its retained series
(ModelTaylor, L2081–L2088). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical

/-- The displacement family retained by the gathered ball. -/
@[expose] noncomputable def retainedFamily {n h : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) : (Fin h → Site 0 0 × Site 0 0) → ℝ :=
  fun r => if R.graph Y r ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)
    then a r else 0

/-- Absolute evaluation of any bounded-degree series uses a finite bound on the legs. -/
theorem originLegs_bounded {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    (hg : 0 < X.eps) : ∀ l, ‖originLegs X Y V l‖ ≤ max 1 X.eps⁻¹ := by
  intro l
  cases l with
  | pole => simp [originLegs, Leg.mapOut, StepData.legs, legValue]
  | noise x => simp [originLegs, Leg.mapOut, StepData.legs, legValue]
  | out x =>
    simp only [originLegs, Function.comp_apply, Leg.mapOut]
    rw [clipped_leg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hg.le)]
    calc
      _ ≤ X.eps⁻¹ * ‖(clipped X Y V (x + Y) : Amb n)‖ :=
        mul_le_mul_of_nonneg_left (ExpSquareTangent.norm_tang_le _ _) (by positivity)
      _ ≤ _ := by simp

/-- The gathered raw polynomial at its actual strength is evaluation of the retained families. -/
theorem gathered_poly_eval {n : ℕ} (R : Restoration ℝ n) (X : StepData) (B : ℝ)
    (Y : Lattice) (V : Config Lattice n) (hM : R.M = X.M')
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) (hg : 0 < X.eps)
    {σ N : ℝ} (hσ : 0 ≤ σ) (ha : InBox (fun _ => σ) (fun _ => N) R.poly) :
    (R.polyRaw B).gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
      (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V =
    ∑ p ∈ polyOrders, B ^ ((p.2 : ℤ) - p.1) *
      (X.eps ^ (2 * p.2) * (polySeries R.sym
        (retainedFamily R Y (R.poly p.1 p.2))).eval (originLegs X Y V)) := by
  rw [gathered_poly R B Y V hσ ha]
  apply Finset.sum_congr rfl
  intro p hp
  have hh : 0 < p.2 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hkeep : FamilyLe σ N (retainedFamily R Y (R.poly p.1 p.2)) := by
    intro S
    refine (Finset.sum_le_sum (fun r _ => ?_)).trans (ha p hp S)
    unfold retainedFamily
    split_ifs
    · exact le_rfl
    · simp only [abs_zero, zero_mul]
      exact mul_nonneg (abs_nonneg _) (FormalContraction.weight_nonneg _ _)
  have he := (polySeries_eval_sum R.sym (retainedFamily R Y (R.poly p.1 p.2))
    hσ hkeep (le_max_left (1 : ℝ) X.eps⁻¹) _ (originLegs_bounded X Y V hg)).2
  rw [he]
  apply congrArg (fun v : ℝ => B ^ ((p.2 : ℤ) - p.1) * v)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro r
  by_cases hr : R.graph Y r ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)
  · simp only [retainedFamily, hr, ite_true]
    rw [poly_clip_eq R X Y V r hh hs (hM ▸ hr)]
    rw [← gramAtom_scaled X Y V R.sym r hg]
    ring
  · simp [retainedFamily, hr]

end SigmaModel.ModelTaylorAux

