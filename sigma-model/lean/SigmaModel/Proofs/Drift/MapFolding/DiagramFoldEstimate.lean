module

public import SigmaModel.Proofs.Drift.MapFolding.FamilyAbsolute
public import SigmaModel.Proofs.Drift.MapFolding.TensorFoldEstimate
public import SigmaModel.Proofs.Drift.MapFolding.BoundedProducts

/-!
# The bulk tensor and its absolutely convergent periodization

L2435–L2438. A family estimate carries its own plane entry and summable
lifts, and its error vanishes where every diagram is a tree.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapFold

open Classical in
theorem diagram_absolute_fold {A J : Type} {d n : ℕ}
    (D : A → DiagramOffsets J (Fin (n + 1)) Lattice) (join : Option J)
    (f : (Fin (n + 1) → Amb d) → A → (J → Lattice) × (Fin (n + 1) → Lattice) → ℝ)
    (hf : ∀ w a, Summable fun z => |f w a z|)
    (hF : ∀ w, Summable fun a => ∑' z, |f w a z|)
    {X : Type} [AddCommGroup X] (P : Periods X) (I : Fin (n + 1) → X)
    (w : Fin (n + 1) → Amb d) :
    let T : DriftTensor d Lattice (n + 1) := fun x v =>
      ∑' a, (D a).planePointSum join 0 x (f v a)
    Summable (fun z : (i : Fin n) → {z : Lattice // P.proj z = I i.succ} =>
      |T (Fin.cons (P.lift (I 0)) (fun i => (z i).val)) w|) := by
  intro T
  let U := (i : Fin n) → {z : Lattice // P.proj z = I i.succ}
  let S := {x : Fin (n + 1) → Lattice |
    x 0 = P.lift (I 0) ∧ (fun i => P.proj (x i)) = I}
  let e (z : U) : S := ⟨Fin.cons (α := fun _ : Fin (n + 1) => Lattice)
    (P.lift (I 0)) (fun i => (z i).val), by
    refine ⟨rfl, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact P.proj_lift _
    · exact (z j).property⟩
  have he : Function.Injective e := by
    intro x y h
    funext i
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val h) i.succ
  have hs : Summable (fun x : S => |T x.val w|) :=
    family_outer_lifts_absolute P D join 0 I (f w) (hf w) (hF w)
  have h : Summable ((fun x : S => |T x.val w|) ∘ e) := hs.comp_injective he
  exact h

open Classical in
theorem diagram_estimate_of_bounds {A J : Type} [Fintype J] {d n : ℕ}
    (D : A → DiagramOffsets J (Fin (n + 1)) Lattice) (join : Option J)
    (f : (Fin (n + 1) → Amb d) → A → (J → Lattice) × (Fin (n + 1) → Lattice) → ℝ)
    (hf : ∀ w a, Summable fun z => |f w a z|)
    (hF : ∀ w, Summable fun a => ∑' z, |f w a z|)
    {c H : ℝ}
    (hj : ∀ a j, join = some j → (D a).crosses j = true)
    (hb : ∀ s : ℕ, ∀ [NeZero s], let P := Periods.square s s
      driftTensorNorm P.dist c (fun I w =>
        (∑' a, (D a).torusDiagramSum P join I (f w a)) -
          driftFoldTensor P (fun x v => ∑' a, (D a).planePointSum join 0 x (f v a)) I w) ≤
        ENNReal.ofReal (H * Real.exp (-c * s))) :
    TensorFoldEstimate c H
      (fun s _ I w => ∑' a, (D a).torusDiagramSum (Periods.square s s) join I (f w a))
      (fun x w => ∑' a, (D a).planePointSum join 0 x (f w a)) :=
  ⟨fun x w => tendsto_torus_diagram_family D join hj 0 x (f w) (hf w) (hF w),
    fun s _ I w => diagram_absolute_fold D join f hf hF (Periods.square s s) I w, hb⟩

open Classical in
theorem diagram_tree_bound {A J : Type} [Fintype J] {d n : ℕ}
    (D : A → DiagramOffsets J (Fin (n + 1)) Lattice) (join : Option J)
    (f : (Fin (n + 1) → Amb d) → A → (J → Lattice) × (Fin (n + 1) → Lattice) → ℝ)
    (hf : ∀ w a, Summable fun z => |f w a z|)
    (hF : ∀ w, Summable fun a => ∑' z, |f w a z|)
    (c : ℝ) (hj : ∀ a j, join = some j → (D a).crosses j = true)
    (hexact : ∀ s : ℕ, ∀ [NeZero s], let P := Periods.square s s
      ∀ (I : Fin (n + 1) → Site s s) (w : Fin (n + 1) → Amb d),
        (∑' a, (D a).torusDiagramSum P join I (f w a)) =
          ∑' a, (D a).planeDiagramSum P join 0 I (f w a)) :
    TensorFoldEstimate c 0
      (fun s _ I w => ∑' a, (D a).torusDiagramSum (Periods.square s s) join I (f w a))
      (fun x w => ∑' a, (D a).planePointSum join 0 x (f w a)) := by
  apply diagram_estimate_of_bounds D join f hf hF hj
  intro s _ P
  unfold driftTensorNorm
  refine iSup_le fun I => iSup_le fun w => iSup_le fun _ => ?_
  change ENNReal.ofReal (_ * |(∑' a, (D a).torusDiagramSum P join I (f w a)) -
    driftFoldTensor P (fun x v => ∑' a, (D a).planePointSum join 0 x (f v a)) I w|) ≤ _
  rw [hexact s I w, family_fold_tensor P D join hj f hf hF I w, sub_self, abs_zero, mul_zero]
  simp

end SigmaModel.DriftMapFold

