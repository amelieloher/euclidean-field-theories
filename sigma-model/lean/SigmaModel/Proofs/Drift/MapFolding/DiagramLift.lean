module

public import SigmaModel.Proofs.Drift.MapFolding.Winding

/-!
# Common lift indices in `DriftMapFolding`

L2238–L2240 and L2435–L2438. A rooted tree recovers positions from
edge displacements. The remaining edges impose closure constraints.
-/

public section

namespace SigmaModel.DriftMapFold

open Classical in
/-- Eliminate the finite position sum using a reconstruction from displacements. -/
theorem sum_lift_reindex {V Z W : Type*} [Fintype V]
    (p : V → Prop) (proj : Z → W) (δ : V → W) (r : W → V) (f : Z → ℝ)
    (hr : ∀ v, p v → r (δ v) = v) (hf : Summable (fun z => |f z|)) :
    (∑ v, ∑' z, if p v ∧ proj z = δ v then f z else 0) =
      ∑' z, if p (r (proj z)) ∧ proj z = δ (r (proj z)) then f z else 0 := by
  classical
  have hs (v : V) : Summable (fun z => if p v ∧ proj z = δ v then f z else 0) := by
    refine hf.of_norm_bounded fun z => ?_
    split <;> simp [Real.norm_eq_abs]
  rw [← Summable.tsum_finsetSum (fun v _ => hs v)]
  refine tsum_congr fun z => ?_
  rw [Finset.sum_eq_single (r (proj z))]
  · intro v _ hne
    exact ite_eq_right fun hv => hne (by rw [hv.2, hr v hv.1])
  · simp

open Classical in
/-- The same elimination for plane positions. -/
theorem tsum_lift_reindex {V Z : Type*} (p : V → Prop)
    (δ : V → Z) (r : Z → V) (f : Z → ℝ) (hr : ∀ v, p v → r (δ v) = v) :
    (∑' v, if p v then f (δ v) else 0) =
      ∑' z, if p (r z) ∧ z = δ (r z) then f z else 0 := by
  classical
  let U : Set V := {v | p v}
  let S : Set Z := {z | p (r z) ∧ z = δ (r z)}
  let e : U ≃ S :=
    { toFun := fun v => ⟨δ v, by
        change p (r (δ v)) ∧ δ v = δ (r (δ v))
        rw [hr v v.property]
        exact ⟨v.property, rfl⟩⟩
      invFun := fun z => ⟨r z, z.property.1⟩
      left_inv := fun v => Subtype.ext (hr v v.property)
      right_inv := fun z => Subtype.ext z.property.2.symm }
  have h1 (v : V) : (if p v then f (δ v) else 0) = U.indicator (f ∘ δ) v := by
    simp [U, Set.indicator]
  have h2 (z : Z) : (if p (r z) ∧ z = δ (r z) then f z else 0) = S.indicator f z := by
    simp [S, Set.indicator]
  simp_rw [h1, h2]
  rw [← tsum_subtype U, ← tsum_subtype S, ← e.tsum_eq]
  rfl

end SigmaModel.DriftMapFold
