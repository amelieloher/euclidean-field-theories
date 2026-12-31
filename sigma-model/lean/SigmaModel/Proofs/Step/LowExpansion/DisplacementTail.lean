module

public import SigmaModel.Proofs.Step.Taylor.FamilyTail
public import SigmaModel.Proofs.Step.Taylor.PolyBudget
public import SigmaModel.Proofs.Step.LowExpansion.OriginSupports
public import SigmaModel.Proofs.Step.FormalContraction.ScaleBounds

/-! Cutting the old displacement families at a finite radius costs an exponential
tail (L2057–L2060). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical LocNear

/-- Restrict the template coefficients by total exterior displacement. -/
noncomputable def cutPoly (A : PolyCoef) (T : ℝ) : PolyCoef :=
  fun j h r => if polyLength r ≤ T then A j h r else 0

theorem cutPoly_finite (A : PolyCoef) (T : ℝ) (j h : ℕ) :
    {r : Fin h → Site 0 0 × Site 0 0 | cutPoly A T j h r ≠ 0}.Finite := by
  apply (displacement_finite h T).subset
  intro r hr
  by_contra hn
  change ¬ polyLength r ≤ T at hn
  exact hr (by simp [cutPoly, hn])

private noncomputable def polyWeightBase {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  ∏ i, (1+√(sqNorm (r i).1))^3 * (1+√(sqNorm (r i).2))^3

private theorem weight_first_eq {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (σ : ℝ) :
    (∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2) =
      polyWeightBase r * Real.exp (σ*polyLength r) := by
  unfold polyWeightBase polyLength polyWeight
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_add, Real.exp_add]
  ring

private theorem weight_comp_le {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (σ : ℝ) :
    (if h = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight σ (1,0)^2 else 0) ≤
      (2*polyWeight σ (1,0)^2) * polyWeightBase r := by
  by_cases hh : h = 1
  · subst h
    let x := 1 + √(sqNorm (r 0).1)
    let y := 1 + √(sqNorm (r 0).2)
    have hx : 1 ≤ x := by dsimp [x]; linarith [Real.sqrt_nonneg (sqNorm (r 0).1)]
    have hy : 1 ≤ y := by dsimp [y]; linarith [Real.sqrt_nonneg (sqNorm (r 0).2)]
    have hd : |dispInner (r 0).1 (r 0).2| ≤ 2*x*y :=
      ExpPolynomialTerms.dispInner_le (r 0).1 (r 0).2
    have hp : x*y ≤ x^3*y^3 := by
      exact mul_le_mul (by simpa using pow_le_pow_right₀ hx (show 1 ≤ 3 by decide))
        (by simpa using pow_le_pow_right₀ hy (show 1 ≤ 3 by decide)) (by positivity) (by positivity)
    simp only [ite_true, Fin.sum_univ_one, polyWeightBase, Fin.prod_univ_one]
    change |dispInner (r 0).1 (r 0).2| * polyWeight σ (1,0)^2 ≤
      (2*polyWeight σ (1,0)^2) * (x^3*y^3)
    calc
      _ ≤ (2*(x^3*y^3)) * polyWeight σ (1,0)^2 :=
        mul_le_mul_of_nonneg_right (hd.trans (by linarith [hp])) (sq_nonneg _)
      _ = _ := by ring
  · simp only [hh,ite_false]
    unfold polyWeightBase
    positivity

/-- The stronger incoming weight pays for the displacement tail even in the
secondary compensation term. -/
theorem pairWeight_tail {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    {σ T : ℝ} (hσ : 0 ≤ σ) (hr : T ≤ polyLength r) :
    pairWeight (σ/2) r ≤ (1+2*polyWeight (σ/2) (1,0)^2) *
      Real.exp (-(σ/2)*T) * pairWeight σ r := by
  let C := 1+2*polyWeight (σ/2) (1,0)^2
  have hn : 0 ≤ polyLength r := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ polyWeightBase r := by unfold polyWeightBase; positivity
  have hE : 1 ≤ Real.exp ((σ/2)*polyLength r) := Real.one_le_exp (by positivity)
  have hcomp := weight_comp_le r (σ/2)
  have hfirst := weight_first_eq r (σ/2)
  have hfirst' := weight_first_eq r σ
  have hp : polyWeightBase r * Real.exp (σ*polyLength r) ≤ pairWeight σ r := by
    rw [← hfirst',pairWeight]
    exact le_add_of_nonneg_right (by split <;> positivity)
  unfold pairWeight
  rw [hfirst]
  calc
    _ ≤ C * (polyWeightBase r * Real.exp ((σ/2)*polyLength r)) := by
      dsimp [C]
      nlinarith only [hcomp,mul_le_mul_of_nonneg_left hE
        (show 0 ≤ (2*polyWeight (σ/2) (1,0)^2)*polyWeightBase r by positivity)]
    _ = C * Real.exp (-(σ/2)*polyLength r) *
        (polyWeightBase r * Real.exp (σ*polyLength r)) := by
      rw [show C * Real.exp (-(σ/2)*polyLength r) *
        (polyWeightBase r * Real.exp (σ*polyLength r)) =
        C*polyWeightBase r*(Real.exp (-(σ/2)*polyLength r)*Real.exp (σ*polyLength r)) by ring,
        ← Real.exp_add]
      rw [show -(σ/2)*polyLength r + σ*polyLength r = σ/2*polyLength r by ring]
      ring
    _ ≤ C * Real.exp (-(σ/2)*T) * pairWeight σ r := by
      have he := Real.exp_le_exp.mpr (show -(σ/2)*polyLength r ≤ -(σ/2)*T by
        nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ σ/2 by positivity)])
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by dsimp [C]; positivity)) hp
        (by positivity) (by dsimp [C]; positivity)

theorem cutPoly_difference {A : PolyCoef} {σ N T : ℝ} {p : ℕ × ℕ}
    (hσ : 0 ≤ σ) (h : FamilyLe σ N (A p.1 p.2)) :
    FamilyLe (σ/2) ((1+2*polyWeight (σ/2) (1,0)^2)*Real.exp (-(σ/2)*T)*N)
      ((A-cutPoly A T) p.1 p.2) := by
  intro S
  calc
    _ ≤ ∑ r ∈ S, ((1+2*polyWeight (σ/2) (1,0)^2)*Real.exp (-(σ/2)*T)) *
        (|A p.1 p.2 r| * pairWeight σ r) := by
      apply Finset.sum_le_sum
      intro r _
      by_cases hr : polyLength r ≤ T
      · simp [cutPoly,hr,Pi.sub_apply]
        exact mul_nonneg (by positivity)
          (mul_nonneg (abs_nonneg _) (FormalContraction.weight_nonneg _ _))
      · simp only [Pi.sub_apply,cutPoly,ite_eq_right hr,sub_zero]
        exact (mul_le_mul_of_nonneg_left (pairWeight_tail r hσ (le_of_not_ge hr))
          (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h S) (by positivity)

end SigmaModel.LowExpansionAux
