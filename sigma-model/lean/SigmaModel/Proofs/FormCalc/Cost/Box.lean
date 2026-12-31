module

public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Proofs.Bg.Forms.Penalty.LinkCosts
public import SigmaModel.Proofs.Bg.Forms.Penalty.PenaltySpeed
public import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
public import SigmaModel.Proofs.FormCalc.Divergence.SitePairBounds

/-!
# Conditional rotation costs

BoxCost, L373–L375 and L5410–L5414, from the rotation field link
and the sum of first-label energies.
-/

public section

open MeasureTheory

namespace SigmaModel
namespace FormCalc.Cost

/-- Positive penalties expressed at the corresponding constant derivative speed. -/
theorem rotation_cost_pair {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (hc : 0 < Fintype.card ι)
    (β h : ℝ) (hβ : 0 < β) (hh : 0 < h)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    (Fintype.card ι : ℝ) * rotCost ν (β / h ^ 2) A =
      minCost (fun _ => h / √β) (oneCls ℝ ν (rotField A)) := by
  have hμ : 0 < β / h ^ 2 := by positivity
  have hs : (√(β / h ^ 2))⁻¹ = h / √β := by
    rw [Real.sqrt_div hβ.le, Real.sqrt_sq hh.le, inv_div]
  rw [((Bg.LinkCosts.proof ι n ν hc).1 A hA).2 _ hμ.le]
  have hv := (Bg.PenaltySpeed.proof ℝ ι n 1 ν _ hμ (oneCls ℝ ν (rotField A))).1
  change _ = minCost (fun _ => (√(β / h ^ 2))⁻¹) _ at hv
  rw [hs] at hv
  exact hv

private theorem box_rotation_arr {n t w : ℕ} (Q : Finset (Site t w))
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) :
    boxArr Q (rotArr (𝕜 := ℝ) (fun _ => 1) fun _ => A) η =
      fun q => oneArr fun x i => rotField A q x i := by
  funext q I
  simp only [boxArr, rotArr, oneArr, one_mul, rotField]
  rw [glue_of_mem q η (I 0).1.property]
  rfl

end FormCalc.Cost

open FormCalc in
theorem FormCalc.BoxCost.proof : FormCalc.BoxCost.Stmt := by
  intro n t w hn β h hβ hh Q hQ η A hA U
  have := isProbabilityMeasure_condLaw hn β Q η
  have hc : 0 < Fintype.card Q := by simpa using hQ.card_pos
  have hf : boxArr Q U η = fun q => oneArr fun x i => rotField A q x i :=
    FormCalc.Cost.box_rotation_arr Q η A
  have he : boxCls β Q U η = oneCls ℝ (condLaw β Q η) (rotField A) := by
    rw [boxCls, hf]
    rfl
  have hform := ((Bg.LinkCosts.proof Q n (condLaw β Q η) hc).1 A hA).1
  refine ⟨?_, ?_, ?_⟩
  · rw [he, hf]
    exact ((Bg.LinkFields.proof Q n (condLaw β Q η)).1 _ hform).1
  · have hv := FormCalc.Cost.rotation_cost_pair (condLaw β Q η) hc β h hβ hh A hA
    simpa only [Fintype.card_coe, ← he, minCost, boxPair] using hv
  · let m := boxPair β h Q U η
    change (∑ x : Q, (siteEnergy m.fst x + siteEnergy m.snd x)) = ‖m‖ ^ 2
    rw [Finset.sum_add_distrib,
      (SitePairBounds.proof ℝ Q n 0 _ m.fst m.fst).1,
      (SitePairBounds.proof ℝ Q n 1 _ m.snd m.snd).1,
      WithLp.prod_norm_sq_eq_of_L2]

end SigmaModel
