module

public import SigmaModel.Proofs.Cost.TraceLow.Interior
public import SigmaModel.Proofs.Cost.TraceLow.Strip

/-! Identification of the retained and discarded path fields with the
path estimates of L5048–L5049, used at L5123. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

open FormCalc

variable {n J : ℕ} (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (B : ℕ → ℝ) (k : ℕ)
    (S : Finset (Site (t 0) (t 0)))

@[expose] noncomputable def retained (p : Fin n × Fin n) (ω : (rectChain t t).LocHistory J n) :
    Idx (Site (t 0) (t 0)) n 1 → ℝ :=
  rotArr (fun x => if x ∈ S then 1 else 0)
    (fun x => costPathFinal (fun l => costAncestorSpin g ω l x) B k (planeGen p.1 p.2)) (ω 0)

@[expose] noncomputable def discarded (p : Fin n × Fin n) (ω : (rectChain t t).LocHistory J n) :
    Idx (Site (t 0) (t 0)) n 1 → ℝ :=
  rotArr (fun x => if x ∈ S then 1 else 0)
    (fun x => planeGen p.1 p.2 -
      costPathFinal (fun l => costAncestorSpin g ω l x) B k (planeGen p.1 p.2)) (ω 0)

theorem retained_continuous (p : Fin n × Fin n) :
    Continuous (retained (J := J) t g B k S p) := by
  unfold retained
  exact rotation_history_continuous (fun ω : (rectChain t t).LocHistory J n => ω 0)
    (continuous_apply _) _ _
    (pathFinal_continuous (rectChain t t) g B k (planeGen p.1 p.2))

theorem discarded_continuous (p : Fin n × Fin n) :
    Continuous (discarded (J := J) t g B k S p) := by
  unfold discarded
  exact rotation_history_continuous (fun ω : (rectChain t t).LocHistory J n => ω 0)
    (continuous_apply _) _ _
    (fun x => continuous_const.sub
      (pathFinal_continuous (rectChain t t) g B k (planeGen p.1 p.2) x))

theorem path_split (p : Fin n × Fin n) (ω : (rectChain t t).LocHistory J n) :
    retained t g B k S p ω + discarded t g B k S p ω =
      rotationOn S (planeGen p.1 p.2) (ω 0) := by
  funext I
  simp only [retained, discarded, rotationOn, rotArr, oneArr, Pi.add_apply, map_sub,
    LinearMap.sub_apply, PiLp.sub_apply]
  ring

theorem retained_length (Q : Finset (Site (t 0) (t 0))) (hS : S ⊆ Q)
    (ω : (rectChain t t).LocHistory J n) :
    rawLength Q (retained t g B k S) ω =
      ∑ p ∈ planes n, ∑ x ∈ S,
        ‖Matrix.toEuclideanLin
          (costPathFinal (fun l => costAncestorSpin g ω l x) B k (planeGen p.1 p.2))
          (ω 0 x : Amb n)‖ ^ 2 := by
  unfold rawLength
  apply Finset.sum_congr rfl
  intro p _
  let v (x : Site (t 0) (t 0)) :=
    Matrix.toEuclideanLin
      (costPathFinal (fun l => costAncestorSpin g ω l x) B k (planeGen p.1 p.2))
      (ω 0 x : Amb n)
  have he : (fun I : Idx Q n 1 => retained t g B k S p ω
      (fun k => ((I k).1, (I k).2))) =
      oneArr (fun (x : Q) (i : Fin n) => (if x.val ∈ S then v x.val else 0) i) := by
    funext I
    by_cases h : (I 0).1.val ∈ S <;> simp [retained, rotArr, oneArr, v, h]
  rw [← arr_one_norm_sq, he, oneArr_norm_sq]
  change (∑ x : Q, ‖if x.val ∈ S then v x.val else 0‖ ^ 2) = ∑ x ∈ S, ‖v x‖ ^ 2
  calc
    _ = ∑ x ∈ Q, ‖if x ∈ S then v x else 0‖ ^ 2 :=
      Finset.sum_coe_sort Q (fun x => ‖if x ∈ S then v x else 0‖ ^ 2)
    _ = ∑ x ∈ Q, if x ∈ S then ‖v x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp_all
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩

end SigmaModel.CostTraceLow
