module

public import SigmaModel.Proofs.Drift.MapFolding.RootedDiagram
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Summing diagrams over the vertex decorations at L2435–L2438

Absolute convergence controls the error after summing the diagrams.
For fixed outer sites it also permits passage to the plane limit.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapFold

private theorem absolute_tsum_bound {A : Type*} {f g : A → ℝ}
    (hg : Summable g) (h : ∀ a, |f a| ≤ g a) : |∑' a, f a| ≤ ∑' a, g a := by
  have hnorm (a : A) : ‖f a‖ ≤ g a := by simpa only [Real.norm_eq_abs] using h a
  have hf := hg.of_nonneg_of_le (fun a => norm_nonneg (f a)) hnorm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hnorm hg)

open Classical in
theorem abs_torusDiagramSum_le {J E X : Type} [Fintype X] [Fintype E] [AddCommGroup X]
    (P : Periods X) (D : DiagramOffsets J E Lattice) (join : Option J)
    (hj : ∀ j, join = some j → D.crosses j = true) (i₀ : E) (I : E → X)
    (f : (J → Lattice) × (E → Lattice) → ℝ) (hf : Summable fun z => |f z|) :
    |D.torusDiagramSum P join I f| ≤ ∑' z, |f z| := by
  classical
  rw [(D.common_lift_indices P join hj i₀ I f hf).1]
  refine absolute_tsum_bound hf fun z => ?_
  unfold DiagramOffsets.restrictExternal
  split_ifs <;> simp [abs_nonneg]

open Classical in
theorem abs_planeDiagramSum_le {J E X : Type} [Fintype X] [Fintype E] [AddCommGroup X]
    (P : Periods X) (D : DiagramOffsets J E Lattice) (join : Option J)
    (hj : ∀ j, join = some j → D.crosses j = true) (i₀ : E) (I : E → X)
    (f : (J → Lattice) × (E → Lattice) → ℝ) (hf : Summable fun z => |f z|) :
    |D.planeDiagramSum P join i₀ I f| ≤ ∑' z, |f z| := by
  classical
  rw [(D.common_lift_indices P join hj i₀ I f hf).2]
  refine absolute_tsum_bound hf fun z => ?_
  unfold DiagramOffsets.restrictExternal
  split_ifs <;> simp [abs_nonneg]

open Classical in
theorem tendsto_torus_diagram_family {A J E : Type} [Fintype E] [Finite J]
    (D : A → DiagramOffsets J E Lattice) (join : Option J)
    (hj : ∀ a j, join = some j → (D a).crosses j = true) (i₀ : E) (I : E → Lattice)
    (f : A → (J → Lattice) × (E → Lattice) → ℝ)
    (hf : ∀ a, Summable fun z => |f a z|) (hB : Summable fun a => ∑' z, |f a z|) :
    Tendsto (fun s : ℕ => ∑' a,
      let P := Periods.square (s + 3) (s + 3)
      (D a).torusDiagramSum P join (fun i => P.proj (I i)) (f a)) atTop
      (𝓝 (∑' a, (D a).planePointSum join i₀ I (f a))) := by
  classical
  refine tendsto_tsum_of_dominated_convergence hB ?_ ?_
  · intro a
    convert (D a).tendsto_torusDiagramSum join (hj a) i₀ I (f a) (hf a) using 1
    unfold DiagramOffsets.planePointSum
    congr 1
    refine tsum_congr fun z => ?_
    simp only [sub_eq_zero]
    split_ifs <;> rfl
  · exact Eventually.of_forall fun s a => by
      rw [Real.norm_eq_abs]
      exact abs_torusDiagramSum_le _ _ _ (hj a) i₀ _ _ (hf a)

open Classical in
theorem diagram_family_winding_bound {A J E : Type} [Fintype E] [Fintype J]
    (s : ℕ) [NeZero s] (D : A → DiagramOffsets J E Lattice) (join : Option J)
    (hj : ∀ a j, join = some j → (D a).crosses j = true) (i₀ : E) (I : E → Site s s)
    (f g : A → (J → Lattice) × (E → Lattice) → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ a, Summable fun z => |f a z|) (hF : Summable fun a => ∑' z, |f a z|)
    (hg : ∀ a, Summable (g a)) (hg₀ : ∀ a z, 0 ≤ g a z)
    (hB : Summable fun a => ∑' z, g a z)
    (hb : ∀ a z, |f a z| ≤ g a z * Real.exp (-(2 * c) * (4 * (D a).length z))) :
    let P := Periods.square s s
    let W := Real.exp (c * (⨆ i, ⨆ j, P.dist (I i) (I j)))
    let F (a : A) := (D a).torusDiagramSum P join I (f a)
    let G (a : A) := (D a).planeDiagramSum P join i₀ I (f a)
    W * |(∑' a, F a) - (∑' a, G a)| ≤ Real.exp (-c * s) * ∑' a, ∑' z, g a z := by
  classical
  intro P W F G
  have hW : 0 < W := Real.exp_pos _
  have hfs : Summable F := hF.of_norm_bounded fun a => by
    rw [Real.norm_eq_abs]
    exact abs_torusDiagramSum_le P _ join (hj a) i₀ I _ (hf a)
  have hgs : Summable G := hF.of_norm_bounded fun a => by
    rw [Real.norm_eq_abs]
    exact abs_planeDiagramSum_le P _ join (hj a) i₀ I _ (hf a)
  have hE (a : A) : W * |F a - G a| ≤ Real.exp (-c * s) * ∑' z, g a z :=
    (D a).fold_winding_bound s join (hj a) i₀ I (f a) (g a) hc (hg a) (hg₀ a)
      (hb a) (fun z => (D a).outer_diameter_le P join i₀ I (f a) z)
  have hL : |∑' a, W * (F a - G a)| ≤ ∑' a, Real.exp (-c * s) * ∑' z, g a z := by
    refine absolute_tsum_bound (hB.mul_left _) fun a => ?_
    rw [abs_mul, abs_of_pos hW]
    exact hE a
  rw [← hfs.tsum_sub hgs, ← abs_of_pos hW, ← abs_mul, ← tsum_mul_left]
  simpa only [tsum_mul_left] using hL

open Classical in
theorem outer_lifts_absolute {J E X : Type} [AddCommGroup X]
    (P : Periods X) (D : DiagramOffsets J E Lattice) (join : Option J) (i₀ : E) (I : E → X)
    (f : (J → Lattice) × (E → Lattice) → ℝ) (hf : Summable fun z => |f z|) :
    let S := {x : E → Lattice | x i₀ = P.lift (I i₀) ∧ (fun i => P.proj (x i)) = I}
    let F (x : S) := |D.planePointSum join i₀ x.val f|
    Summable F ∧ (∑' x, F x) ≤ ∑' z, |f z| := by
  classical
  intro S F
  let p (z : (J → Lattice) × (E → Lattice)) :=
    (D.readPositions join i₀ (P.lift (I i₀)) z).2.2
  let W (x : E → Lattice) := ∑' z : p ⁻¹' {x}, |f z.val|
  have hW : HasSum W (∑' z, |f z|) := hf.hasSum.tsum_fiberwise p
  have hF (x : S) : F x ≤ W x := by
    let U := p ⁻¹' ({x.val} : Set (E → Lattice))
    let cl (z : (J → Lattice) × (E → Lattice)) :=
      let r := D.readPositions join i₀ (P.lift (I i₀)) z
      ∀ j, z.1 j = (D.displacements r.1 r.2.1 r.2.2).1 j
    have hk : x.val i₀ = P.lift (I i₀) := x.property.1
    have he : D.planePointSum join i₀ x.val f = ∑' z : U, if cl z.val then f z.val else 0 := by
      unfold DiagramOffsets.planePointSum
      rw [tsum_subtype U (fun z => if cl z then f z else 0)]
      simp only [hk]
      refine tsum_congr fun z => ?_
      by_cases hz : p z = x.val
      · have hz' : z ∈ U := hz
        rw [Set.indicator_of_mem hz']
        by_cases hn : cl z
        · rw [ite_eq_left (show cl z ∧ p z = x.val from ⟨hn, hz⟩), ite_eq_left hn]
        · rw [ite_eq_right (show ¬ (cl z ∧ p z = x.val) from fun H => hn H.1), ite_eq_right hn]
      · have hz' : z ∉ U := hz
        rw [Set.indicator_of_notMem hz',
          ite_eq_right (show ¬ (cl z ∧ p z = x.val) from fun H => hz H.2)]
    change |D.planePointSum join i₀ x.val f| ≤ ∑' z : U, |f z.val|
    rw [he]
    refine absolute_tsum_bound (hf.subtype U) fun z => ?_
    split_ifs <;> simp [abs_nonneg]
  have hf' : Summable F :=
    (hW.summable.subtype S).of_nonneg_of_le (fun _ => abs_nonneg _) hF
  refine ⟨hf', (hf'.tsum_le_tsum hF (hW.summable.subtype S)).trans ?_⟩
  rw [← hW.tsum_eq]
  exact hW.summable.tsum_subtype_le W S (fun _ => tsum_nonneg fun _ => abs_nonneg _)

open Classical in
/-- The fold of the summed bulk diagrams is the sum of their folds. -/
theorem fold_plane_diagram_family {A J E X : Type} [Fintype E] [Fintype X] [AddCommGroup X]
    (P : Periods X) (D : A → DiagramOffsets J E Lattice) (join : Option J)
    (hj : ∀ a j, join = some j → (D a).crosses j = true) (i₀ : E) (I : E → X)
    (f : A → (J → Lattice) × (E → Lattice) → ℝ)
    (hf : ∀ a, Summable fun z => |f a z|) (hB : Summable fun a => ∑' z, |f a z|) :
    (∑' a, (D a).planeDiagramSum P join i₀ I (f a)) =
      ∑' x : {x : E → Lattice // x i₀ = P.lift (I i₀) ∧ (fun i => P.proj (x i)) = I},
        ∑' a, (D a).planePointSum join i₀ x.val (f a) := by
  classical
  let S : Set (E → Lattice) := {x | x i₀ = P.lift (I i₀) ∧ (fun i => P.proj (x i)) = I}
  let F (a : A) (x : S) := (D a).planePointSum join i₀ x.val (f a)
  have h (a : A) := outer_lifts_absolute P (D a) join i₀ I (f a) (hf a)
  have hb : Summable fun a => ∑' x, |F a x| :=
    hB.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun a => (h a).2
  have hsum : Summable (Function.uncurry F) := by
    apply Summable.of_norm
    simp only [Real.norm_eq_abs]
    exact (summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨fun a => (h a).1, hb⟩
  change _ = ∑' x : S, ∑' a, F a x
  rw [hsum.tsum_comm]
  exact tsum_congr fun a => (D a).fold_planePointSum P join (hj a) i₀ I (f a) (hf a)

end SigmaModel.DriftMapFold

