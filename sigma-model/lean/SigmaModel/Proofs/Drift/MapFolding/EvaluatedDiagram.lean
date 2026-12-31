module

public import SigmaModel.Proofs.Drift.MapFolding.RootedDiagram
public import SigmaModel.Proofs.Drift.MapFolding.EdgeProduct

/-!
# The kernel product of a fixed diagram

L2435–L2438. On a finite quotient a diagram is a product of folded
edges, summed over its action vertices. Its lift representation uses
independent absolute edge displacements.
-/

public section

namespace SigmaModel.DriftMapFold.DiagramOffsets

open Classical in
/-- Insert the independent edge lifts in the product at each action position. -/
theorem torus_eq_folded_edge_product {X J E : Type}
    [AddCommGroup X] [Fintype X] [Fintype J] [Fintype E]
    (D : DiagramOffsets J E Lattice) (P : Periods X) (join : Option J) (I : E → X)
    (C : J → Lattice → ℝ) (R : E → Lattice → ℝ)
    (hC : ∀ j, Summable fun z => |C j z|) (hR : ∀ i, Summable fun z => |R i z|) :
    let f (z : (J → Lattice) × (E → Lattice)) :=
      (∏ j, C j (z.1 j)) * ∏ i, R i (z.2 i)
    let dq (a t : X) := (D.map P.proj).displacements a t I
    D.torusDiagramSum P join I f =
      ∑ a : X, ∑ t : X, if join = none → t = 0 then
        (∏ j, ∑' z : {z : Lattice // P.proj z = (dq a t).1 j}, C j z) *
        (∏ i, ∑' z : {z : Lattice // P.proj z = (dq a t).2 i}, R i z)
      else 0 := by
  classical
  intro f dq
  unfold torusDiagramSum
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single I]
  · let cond := join = none → t = 0
    by_cases ht : cond
    · rw [ite_eq_left (show join = none → t = 0 from ht),
        (edge_product_fold P C R hC hR (dq a t).1 (dq a t).2).2]
      refine tsum_congr fun z => ?_
      have hh : projectEdges P.proj z = dq a t ↔
          (∀ j, P.proj (z.1 j) = (dq a t).1 j) ∧ (∀ i, P.proj (z.2 i) = (dq a t).2 i) := by
        rw [Prod.ext_iff, funext_iff, funext_iff]
        rfl
      by_cases h : projectEdges P.proj z = dq a t
      · have h₁ : ((a, t, I).2.2 = I ∧ (join = none → (a, t, I).2.1 = 0)) ∧
            projectEdges P.proj z = dq a t := ⟨⟨rfl, ht⟩, h⟩
        rw [ite_eq_left h₁, ite_eq_left (hh.mp h)]
      · have h₁ : ¬ (((a, t, I).2.2 = I ∧ (join = none → (a, t, I).2.1 = 0)) ∧
            projectEdges P.proj z = dq a t) := fun H => h H.2
        rw [ite_eq_right h₁, ite_eq_right (mt hh.mpr h)]
    · rw [ite_eq_right (show ¬ (join = none → t = 0) from ht)]
      calc
        _ = ∑' _ : (J → Lattice) × (E → Lattice), (0 : ℝ) := by
          refine tsum_congr fun z => ite_eq_right fun h => ht h.1.2
        _ = 0 := tsum_zero
  · intro v _ hv
    calc
      _ = ∑' _ : (J → Lattice) × (E → Lattice), (0 : ℝ) := by
        refine tsum_congr fun z => ite_eq_right fun h => hv h.1.1
      _ = 0 := tsum_zero
  · simp

end SigmaModel.DriftMapFold.DiagramOffsets

