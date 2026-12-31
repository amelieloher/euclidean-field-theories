module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases

/-! Measurable choice of a representative value on the good event, L4058–L4068. -/

public section

open Set MeasureTheory TopologicalSpace
namespace SigmaModel.LiftErrorApproxProof

/-- If all values in each open good fibre have a small oscillation, a measurable
output-only value approximates them with this oscillation bound. -/
theorem measurable_output_approximation {X Y : Type*}
    [TopologicalSpace X] [SeparableSpace X] [Nonempty X] [MeasurableSpace Y]
    {G : X → Y → Prop} {f : X → Y → ℝ} {A B : ℝ}
    (hB : 0 ≤ B)
    (hopen : ∀ y, IsOpen {x | G x y})
    (hG : ∀ x, MeasurableSet {y | G x y})
    (hf : ∀ x, Measurable (f x))
    (hbound : ∀ x y, G x y → |f x y| ≤ B)
    (hosc : ∀ x x' y, G x y → G x' y → |f x y - f x' y| ≤ A) :
    ∃ out : Y → ℝ, Measurable out ∧ (∀ y, |out y| ≤ B) ∧
      ∀ x y, G x y → |f x y - out y| ≤ A := by
  classical
  let u : ℕ → X := denseSeq X
  have hd : DenseRange u := denseRange_denseSeq X
  let S : Set Y := ⋃ k : ℕ, {y | G (u k) y}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun k => hG (u k)
  let P (y : Y) (k : ℕ) : Prop := G (u k) y ∨ y ∉ S
  have hP (y : Y) : ∃ k, P y k := by
    by_cases hy : y ∈ S
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr hy⟩
  let j (y : Y) := Nat.find (hP y)
  have hj : Measurable j := measurable_find hP (fun k => (hG (u k)).union hS.compl)
  let out (y : Y) := if y ∈ S then f (u (j y)) y else 0
  have hsel : ∀ y ∈ S, G (u (j y)) y := by
    intro y hy
    exact (Nat.find_spec (hP y)).resolve_right (not_not_intro hy)
  have hmeas : Measurable (fun y => f (u (j y)) y) := by
    intro s hs
    have he : (fun y => f (u (j y)) y) ⁻¹' s =
        ⋃ k : ℕ, (j ⁻¹' {k}) ∩ (f (u k) ⁻¹' s) := by
      ext y
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨j y, rfl, h⟩, fun ⟨k, hk, h⟩ => hk.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun k => (hj (measurableSet_singleton k)).inter (hf _ hs)
  refine ⟨out, hmeas.ite hS measurable_const, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ S
    · simpa only [out, hy, ite_true] using hbound _ y (hsel y hy)
    · simpa only [out, hy, ite_false, abs_zero] using hB
  · intro x y hxy
    have hex : ∃ k, G (u k) y := (hd.exists_mem_open (hopen y) ⟨x,hxy⟩)
    have hy : y ∈ S := mem_iUnion.mpr hex
    simpa only [out, hy, ite_true] using hosc x (u (j y)) y hxy (hsel y hy)

end SigmaModel.LiftErrorApproxProof

