module

public import SigmaModel.Proofs.Drift.MapFolding.DiagramSums
public import SigmaModel.Defs.Drift.Tensors

/-!
# The one-lift tensor of a convergent diagram family

L2435–L2438. The common-index sum identifies the bulk entries and their
periodization. In the tree case the sum has no winding contribution.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapFold

open Classical in
theorem family_fold_tensor {A J : Type} {d n : ℕ} [Fintype J]
    {X : Type} [AddCommGroup X] [Fintype X]
    (P : Periods X) (D : A → DiagramOffsets J (Fin (n + 1)) Lattice)
    (join : Option J) (hj : ∀ a j, join = some j → (D a).crosses j = true)
    (f : (Fin (n + 1) → Amb d) → A → (J → Lattice) × (Fin (n + 1) → Lattice) → ℝ)
    (hf : ∀ w a, Summable fun z => |f w a z|)
    (hB : ∀ w, Summable fun a => ∑' z, |f w a z|)
    (I : Fin (n + 1) → X) (w : Fin (n + 1) → Amb d) :
    let T : DriftTensor d Lattice (n + 1) := fun x v =>
      ∑' a, (D a).planePointSum join 0 x (f v a)
    driftFoldTensor P T I w = ∑' a, (D a).planeDiagramSum P join 0 I (f w a) := by
  classical
  intro T
  rw [fold_plane_diagram_family P D join hj 0 I (f w) (hf w) (hB w)]
  let V := (i : Fin n) → {x : Lattice // P.proj x = I i.succ}
  let S : Set (Fin (n + 1) → Lattice) :=
    {x | x 0 = P.lift (I 0) ∧ (fun i => P.proj (x i)) = I}
  let e : V ≃ S :=
    { toFun := fun v => ⟨Fin.cons (P.lift (I 0)) (fun i => (v i).val), by
        refine ⟨rfl, ?_⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact P.proj_lift _
        · exact (v j).property⟩
      invFun := fun x i => ⟨x.val i.succ, congrFun x.property.2 i.succ⟩
      left_inv := fun v => by funext i; rfl
      right_inv := fun x => Subtype.ext (by
        funext i
        refine Fin.cases x.property.1.symm (fun j => rfl) i) }
  change (∑' z : V, T (Fin.cons (P.lift (I 0)) (fun i => (z i).val)) w) =
    ∑' x : S, T x.val w
  exact e.tsum_eq (fun x : S => T x.val w)

open Classical in
theorem family_tree_fold {A J E X : Type} [AddCommGroup X] [Fintype X] [Fintype E]
    (P : Periods X) (D : A → DiagramOffsets J E Lattice) (join : Option J)
    (hj : ∀ a j, join = some j → (D a).crosses j = true)
    (htree : ∀ j, join = some j) (i₀ : E) (I : E → X)
    (f : A → (J → Lattice) × (E → Lattice) → ℝ)
    (hf : ∀ a, Summable fun z => |f a z|) :
    (∑' a, (D a).torusDiagramSum P join I (f a)) =
      ∑' a, (D a).planeDiagramSum P join i₀ I (f a) := by
  exact tsum_congr fun a => (D a).fold_tree P join (hj a) htree i₀ I (f a) (hf a)

end SigmaModel.DriftMapFold
