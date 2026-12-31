import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
Riesz representation on the closure of a set of gradients.
The indexing of gradients need not be injective.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open scoped InnerProductSpace Topology

theorem represent {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nonempty ι] (d : ι → E) (s : ι → ℝ)
    (add : ∀ i j, ∃ l, d l = d i + d j ∧ s l = s i + s j)
    (scale : ∀ (c : ℝ) i, ∃ l, d l = c • d i ∧ s l = c * s i)
    (bounded : ∃ C : ℝ, ∀ i, |s i| ≤ C * ‖d i‖) :
    ∃! u : E, u ∈ closure (Set.range d) ∧ ∀ i, ⟪u,d i⟫_ℝ = s i := by
  obtain ⟨C,hC⟩ := bounded
  have unique {i j} (h : d i = d j) : s i = s j := by
    obtain ⟨k,hk,hk'⟩ := scale (-1) j
    obtain ⟨l,hl,hl'⟩ := add i k
    have H := hC l
    rw [hl,hk,h,neg_one_smul,add_neg_cancel,norm_zero,mul_zero,
         hl',hk',neg_one_mul,← sub_eq_add_neg,abs_nonpos_iff,sub_eq_zero] at H
    exact H
  let V : Submodule ℝ E :=
    { carrier := Set.range d
      add_mem' := by
        rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
        obtain ⟨l,h,_⟩ := add i j
        exact ⟨l,h⟩
      zero_mem' := by
        obtain ⟨i⟩ := (inferInstance : Nonempty ι)
        obtain ⟨l,h,_⟩ := scale 0 i
        exact ⟨l,h.trans (zero_smul _ _)⟩
      smul_mem' := by
        rintro c _ ⟨i,rfl⟩
        obtain ⟨l,h,_⟩ := scale c i
        exact ⟨l,h⟩ }
  have repr (x : V) : ∃ i, d i = x.val := x.property
  choose a ha using repr
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun x => s (a x)
      map_add' := by
        intro x y
        obtain ⟨l,h,h'⟩ := add (a x) (a y)
        exact (unique (show d (a (x+y)) = d l by rw [h,ha,ha,ha];rfl)).trans h'
      map_smul' := by
        intro c x
        obtain ⟨l,h,h'⟩ := scale c (a x)
        exact (unique (show d (a (c • x)) = d l by rw [h,ha,ha];rfl)).trans h' }
  have hL (x : V) : ‖L x‖ ≤ C * ‖x‖ := by
    have hx := hC (a x)
    rw [ha] at hx
    exact hx
  obtain ⟨M,hM,-⟩ := exists_extension_norm_eq V (L.mkContinuous C hL)
  let v := (InnerProductSpace.toDual ℝ E).symm M
  let W := V.topologicalClosure
  haveI : IsClosed (W : Set E) := V.isClosed_topologicalClosure
  haveI : CompleteSpace W := IsClosed.completeSpace_coe
  let u := W.starProjection v
  have hu : u ∈ closure (Set.range d) :=
    (W.orthogonalProjectionOnto v).property
  have eq (i : ι) : ⟪u,d i⟫_ℝ = s i := by
    let x : V := ⟨d i,show d i ∈ Set.range d from ⟨i,rfl⟩⟩
    have he := Submodule.starProjection_inner_eq_zero (K:=W) v (d i)
      (V.le_topologicalClosure x.property)
    rw [inner_sub_left,sub_eq_zero] at he
    refine he.symm.trans ?_
    change ⟪(InnerProductSpace.toDual ℝ E).symm M,x.val⟫_ℝ = s i
    rw [InnerProductSpace.toDual_symm_apply,hM]
    exact unique (ha x)
  refine ⟨u,⟨hu,eq⟩,?_⟩
  intro w hw
  have same : Set.EqOn (fun x => ⟪w,x⟫_ℝ) (fun x => ⟪u,x⟫_ℝ) (Set.range d) := by
    rintro _ ⟨i,rfl⟩
    exact (hw.2 i).trans (eq i).symm
  have hsub : w-u ∈ closure (Set.range d) := W.sub_mem hw.1 hu
  have zero : ⟪w-u,w-u⟫_ℝ = 0 := by
    rw [inner_sub_left,sub_eq_zero]
    exact same.closure (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) hsub
  rwa [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at zero

#print axioms represent

end YM.HS.Weak
