module

public import SigmaModel.Statements.Step.Formal
public import SigmaModel.Proofs.Loc.Near.PolygonGeometry
import all SigmaModel.Proofs.Step.Taylor.FamilyTail
import SigmaModel.Proofs.Step.FormalContraction.ScaleBounds

/-!
# Polynomial displacements in the formal step, L1962 and L2238

A long displacement may be removed together with its complete affine
compensation. The weight estimates adapt Step/Taylor/FamilyTail.lean
in sigma-model.
-/

public section

namespace SigmaModel.DriftTorusMatch

open ModelTaylorAux LocNear PolynomialSums FormalContraction

private theorem pairWeight_upper {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0)
    (h : ℝ) (hh : 0 ≤ h) :
    pairWeight h r ≤
      (1+3*polyWeight h (1,0)^2)*polynomialWeight r * Real.exp (h*polyLength r) := by
  have hp : polynomialWeight r * Real.exp (h * polyLength r) =
      ∏ i, polyWeight h (r i).1 * polyWeight h (r i).2 := by
    unfold polynomialWeight polyLength polyWeight
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_add, Real.exp_add]
    ring
  have he : 1 ≤ Real.exp (h*polyLength r) := Real.one_le_exp
    (mul_nonneg hh (by unfold polyLength; positivity))
  have hc : 1 + |compensation r| ≤ 3 * polynomialWeight r := compensation_polyWeight r
  have hw : 0 ≤ polynomialWeight r := zero_le_one.trans (polynomialWeight_one r)
  unfold pairWeight
  rw [← hp]
  by_cases hm : m = 1
  · subst m
    simp only [compensation, ite_true, Fin.sum_univ_one] at hc ⊢
    have h₁ : |dispInner (r 0).1 (r 0).2| * polyWeight h (1,0)^2 ≤
        3 * polyWeight h (1,0)^2 * polynomialWeight r := by
      calc
        _ ≤ (3 * polynomialWeight r) * polyWeight h (1,0)^2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
        _ = _ := by ring
    have h₂ := le_mul_of_one_le_right
      (show 0 ≤ 3*polyWeight h (1,0)^2*polynomialWeight r by positivity) he
    calc
      _ ≤ polynomialWeight r * Real.exp (h*polyLength r) +
          3*polyWeight h (1,0)^2*polynomialWeight r*Real.exp (h*polyLength r) :=
        add_le_add le_rfl (h₁.trans h₂)
      _ = _ := by ring
  · simp only [hm, ite_false, add_zero]
    have hC : 1 ≤ 1+3*polyWeight h (1,0)^2 := le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ (1+3*polyWeight h (1,0)^2) *
          (polynomialWeight r * Real.exp (h*polyLength r)) :=
        le_mul_of_one_le_left (by positivity) hC
      _ = _ := by ring

/-- Keep displacements whose combined length is at most R. -/
noncomputable def cutPoly (a : PolyCoef) (R : ℝ) : PolyCoef :=
  fun j m r => if polyLength r ≤ R then a j m r else 0

theorem cutFamily_tail {m : ℕ} {h σ N : ℝ} (hh : 0 ≤ h) (hσ : 2*h ≤ σ)
    {a : (Fin m → Site 0 0 × Site 0 0) → ℝ} (ha : FamilyLe σ N a) (R : ℝ) :
    FamilyLe h ((1+3*polyWeight h (1,0)^2) * Real.exp (-h*R)*N)
      (fun r => a r - if polyLength r ≤ R then a r else 0) := by
  let C := 1+3*polyWeight h (1,0)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro S
  have hb (r : Fin m → Site 0 0 × Site 0 0) :
      |a r - if polyLength r ≤ R then a r else 0| * pairWeight h r ≤
        C * Real.exp (-h*R) * (|a r| * pairWeight σ r) := by
    by_cases hr : polyLength r ≤ R
    · simp only [hr, ite_true, sub_self, abs_zero, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (weight_nonneg _ _))
    · simp only [hr, ite_false, sub_zero]
      have hl : 0 ≤ polyLength r := by unfold polyLength; positivity
      have he : Real.exp (h*polyLength r) ≤
          Real.exp (-h*R) * Real.exp (σ*polyLength r) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h₁ := mul_le_mul_of_nonneg_right hσ hl
        have h₂ := mul_le_mul_of_nonneg_left (le_of_not_ge hr) hh
        linarith
      have hw := zero_le_one.trans (polynomialWeight_one r)
      calc
        _ ≤ |a r| * (C * polynomialWeight r * Real.exp (h*polyLength r)) :=
          mul_le_mul_of_nonneg_left (pairWeight_upper r h hh) (abs_nonneg _)
        _ ≤ |a r| * (C * polynomialWeight r *
            (Real.exp (-h*R) * Real.exp (σ*polyLength r))) := by gcongr
        _ = C * Real.exp (-h*R) *
            (|a r| * (polynomialWeight r * Real.exp (σ*polyLength r))) := by ring
        _ ≤ _ := by gcongr; exact pairWeight_exp r σ
  calc
    _ ≤ ∑ r ∈ S, C * Real.exp (-h*R) * (|a r| * pairWeight σ r) :=
      Finset.sum_le_sum fun r _ => hb r
    _ = C * Real.exp (-h*R) * ∑ r ∈ S, |a r| * pairWeight σ r := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ha S) (by positivity)

/-- Truncation preserves the box and its tail has the same exponential
factor at half the minimum available rate. -/
theorem cutPoly_box {h N : ℝ} (hh : 0 ≤ h) {σ : ℕ × ℕ → ℝ} {a : PolyCoef}
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p)
    (ha : InBox σ (fun _ => N) a) (R : ℝ) :
    InBox (fun _ => h) (fun _ => N) a ∧
    InBox (fun _ => h) (fun _ => N) (cutPoly a R) ∧
    InBox (fun _ => h) (fun _ => (1+3*polyWeight h (1,0)^2)*Real.exp (-h*R)*N)
      (a-cutPoly a R) := by
  have hb : InBox (fun _ => h) (fun _ => N) a := by
    intro p hp
    exact bound_rate_mono (ha p hp) (by linarith [hσ p hp])
  refine ⟨hb, ?_, ?_⟩
  · intro p hp S
    refine (Finset.sum_le_sum (fun r _ => ?_)).trans (hb p hp S)
    unfold cutPoly
    split_ifs
    · exact le_rfl
    · simp only [abs_zero, zero_mul]
      exact mul_nonneg (abs_nonneg _) (weight_nonneg _ _)
  · intro p hp
    exact cutFamily_tail hh (hσ p hp) (ha p hp) R

end SigmaModel.DriftTorusMatch
