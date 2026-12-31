module

public import SigmaModel.Proofs.Cost.LiftOne.Moments
public import SigmaModel.Proofs.Loc.History.Restriction
public import SigmaModel.Proofs.Point.Return.ErrorColumns

/-! Restrict the column defects of the lift to the stopped history, L8051–L8055. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.FieldDyadicDrift

variable {n L J k : ℕ} [NeZero L] {X : TorusChain}

private theorem restrict_product (D : ℕ → LiftStepData n L)
    (q : X.LocHistory J n) (hk : k ≤ J) (i m : ℕ) (him : i + m ≤ k) :
    X.liftHistoryProduct D i m (fun j => q (Fin.castLE (Nat.succ_le_succ hk) j)) =
      X.liftHistoryProduct D i m q := by
  unfold TorusChain.liftHistoryProduct
  apply CostLiftOne.product_congr
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).2
  simp only [TorusChain.liftHistoryStep, dite_eq_left (show j < k by omega),
    dite_eq_left (show j < J by omega)]
  rfl

open Classical in
theorem stopped_columns (hn : 3 ≤ n) (g : ℕ → StepGrid) (Ag : ℕ → ℝ)
    (b : ℕ → ℝ) (β : ℝ) (hc : X.IsCompatible g J)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i) (hk : k ≤ J)
    (D : ℕ → LiftStepData n L) (p : ℝ) (C : Fin k → ℝ)
    (hsm : ∀ j < k, LiftSmoothKernel ((D j).kernel X j))
    (hcol : ∀ (i : Fin k) (α : LiftLabel (X.Grp k) n),
      let e := X.liftHistoryError D g b β (Fin.castLE hk i)
        (fun q => X.pointLiftedArray D q (i.val+1) k (by omega) (Pi.single α 1))
      let ν := X.locHistoryLaw (n := n) g b β J
      MemLp e (ENNReal.ofReal p) ν ∧ eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C i)) :
    ∀ (i : Fin k) (α : LiftLabel (X.Grp k) n),
      let e := X.liftHistoryError D g b β i
        (fun q => X.pointLiftedArray D q (i.val+1) k (by omega) (Pi.single α 1))
      let ν := X.locHistoryLaw (n := n) g b β k
      MemLp e (ENNReal.ofReal p) ν ∧ eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C i) := by
  let R : X.LocHistory J n → X.LocHistory k n :=
    fun q j => q (Fin.castLE (Nat.succ_le_succ hk) j)
  have hm : Measurable R := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmap : Measure.map R (X.locHistoryLaw (n := n) g b β J) =
      X.locHistoryLaw g b β k :=
    LocHistoryRestriction.proof n hn g Ag b β J X hc hr k hk
  intro i α e ν
  have he : (e ∘ R) = X.liftHistoryError D g b β (Fin.castLE hk i)
      (fun q => X.pointLiftedArray D q (i.val+1) k (by omega) (Pi.single α 1)) := by
    funext q
    unfold e Function.comp TorusChain.liftHistoryError TorusChain.pointLiftedArray
    dsimp only [R]
    rw [restrict_product D q hk (i.val+1) (k-(i.val+1)) (by omega)]
    rfl
  obtain ⟨hmem, hnorm⟩ := hcol i α
  rw [← he] at hmem hnorm
  have hme : AEStronglyMeasurable e (Measure.map R (X.locHistoryLaw g b β J)) :=
    (PointReturn.column_measurable D g Ag b β le_rfl (by omega : 2 ≤ n)
      (fun j hj => hr j (hj.trans_le hk)) hsm i α).aestronglyMeasurable
  have hmem' := (memLp_map_measure_iff hme hm.aemeasurable).mpr hmem
  have hnorm' := eLpNorm_map_measure (p := ENNReal.ofReal p) hme hm.aemeasurable
  rw [hmap] at hmem' hnorm'
  exact ⟨hmem', hnorm'.trans_le hnorm⟩

end SigmaModel.FieldDyadicDrift
