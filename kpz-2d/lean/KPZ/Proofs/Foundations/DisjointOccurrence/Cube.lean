module

public import KPZ.Statements.Foundations.DisjointOccurrence
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Reimer's inequality on the cube

We use the certificate vectors and tensor kernel of Borgs–Chayes–Randall,
Sections 4–5. The dimension argument takes place on functions
supported in the first event.
-/

open Matrix BigOperators
open scoped Matrix

namespace KPZ.Foundations

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def kernelBit (x y : Bool) : ℚ := if x = y then 2 else -1

private noncomputable def certBit (fixed : Prop) (x y : Bool) : ℤ := by
  classical
  exact if y = x then 1 else if fixed then 0 else 2

private noncomputable def certVector (S : Set ι) (x y : ι → Bool) : ℤ :=
  ∏ i, certBit (i ∈ S) (x i) (y i)

private def kernel : Matrix (ι → Bool) (ι → Bool) ℚ :=
  of fun y z => ∏ i, kernelBit (y i) (z i)

-- The rows labelled by bit strings recover the original coordinates.
-- The other rows give the additional squares in the Gram representation.
private def featureBit (a : Option Bool) (b : Bool) : ℚ :=
  match a with
  | none => if b then -1 else 1
  | some c => if c = b then 1 else 0

private def feature : Matrix (ι → Option Bool) (ι → Bool) ℚ :=
  of fun a b => ∏ i, featureBit (a i) (b i)

private lemma sum_prod_cube {β : Type} [Fintype β] (g : ι → β → ℚ) :
    (∑ a : ι → β, ∏ i, g i (a i)) = ∏ i, ∑ b : β, g i b := by
  classical
  simpa only [Fintype.piFinset_univ] using
    Finset.sum_prod_piFinset (Finset.univ : Finset β) g

private lemma featureBit_gram (x y : Bool) :
    (∑ a : Option Bool, featureBit a x * featureBit a y) = kernelBit x y := by
  cases x <;> cases y <;>
    norm_num [Fintype.sum_option, Fintype.sum_bool, featureBit, kernelBit]

private lemma feature_gram : (feature (ι := ι))ᵀ * (feature (ι := ι)) = kernel := by
  ext x y
  simp only [Matrix.mul_apply, transpose_apply, feature, Matrix.of_apply,
    ← Finset.prod_mul_distrib, kernel]
  rw [sum_prod_cube (fun i a => featureBit a (x i) * featureBit a (y i))]
  simp only [featureBit_gram]

private lemma feature_recovers (f : (ι → Bool) → ℚ) (x : ι → Bool) :
    (feature *ᵥ f) (fun i => some (x i)) = f x := by
  classical
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_eq_single x ?_ (fun h => (h (Finset.mem_univ _)).elim) |>.trans ?_
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hy (funext h).symm
    have hz : (feature (ι := ι)) (fun i => some (x i)) y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    change (feature (ι := ι)) (fun i => some (x i)) y * f y = 0
    rw [hz, zero_mul]
  · simp [feature, featureBit]

omit [DecidableEq ι] in
private lemma certVector_apply_of_not_mem {S : Set ι} {x y : ι → Bool}
    (h : ¬ ∀ i ∈ S, y i = x i) : certVector S x y = 0 := by
  classical
  push Not at h
  obtain ⟨i, hi, hne⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [certBit, hi, hne])

private lemma kernel_mulVec_cert_eq_zero {S : Set ι} {x y : ι → Bool}
    {i : ι} (hi : i ∉ S) (hxy : y i = x i) :
    (kernel *ᵥ fun z => (certVector S x z : ℚ)) y = 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, kernel, Matrix.of_apply, certVector,
    Int.cast_prod, ← Finset.prod_mul_distrib]
  rw [sum_prod_cube (fun i b => kernelBit (y i) b * (certBit (i ∈ S) (x i) b : ℚ))]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hxy, Fintype.sum_bool]
  cases x i <;> norm_num [kernelBit, certBit, hi]

omit [DecidableEq ι] in
private lemma certVector_mod_two (S : Set ι) (x y : ι → Bool) :
    (certVector S x y : ZMod 2) = if y = x then 1 else 0 := by
  classical
  by_cases h : y = x
  · subst y
    simp [certVector, certBit]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra! he
      exact h (funext he)
    rw [ite_eq_right h, certVector, Int.cast_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hm : i ∈ S
    · simp [certBit, hi, hm]
    · rw [certBit, ite_eq_right hi, ite_eq_right hm, Int.cast_ofNat]
      decide

omit [DecidableEq ι] in
private lemma certVector_independent {X : Set (ι → Bool)} [Fintype X] (S : X → Set ι) :
    LinearIndependent ℚ (fun x : X => fun y => (certVector (S x) x.val y : ℚ)) := by
  classical
  -- Evaluating on the certified points gives an integer minor that is the identity modulo two.
  let M : Matrix X X ℤ := of (fun y x => certVector (S x) x.val y.val)
  have hmod : M.map (fun a => (a : ZMod 2)) = 1 := by
    ext y x
    simp only [Matrix.map_apply, M, Matrix.of_apply, certVector_mod_two, Matrix.one_apply,
      Subtype.val_inj]
  have hdet : M.det ≠ 0 := by
    intro hz
    have hc := Int.cast_det (R := ZMod 2) M
    rw [hz, Int.cast_zero, hmod, Matrix.det_one] at hc
    exact zero_ne_one hc
  have hdetQ : (M.map (fun a => (a : ℚ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hdet
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have hMc : (M.map (fun a => (a : ℚ))) *ᵥ c = 0 := by
    funext y
    have hy := congrFun hc y.val
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply, M, Matrix.of_apply, mul_comm] using hy
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetQ hMc)

private lemma feature_dot (f g : (ι → Bool) → ℚ) :
    (feature *ᵥ f) ⬝ᵥ (feature *ᵥ g) = g ⬝ᵥ (kernel *ᵥ f) := by
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, feature_gram]

private lemma feature_disjoint_spans {X Y : Type}
    {f : X → (ι → Bool) → ℚ} {g : Y → (ι → Bool) → ℚ}
    (h : ∀ x y, (feature *ᵥ f x) ⬝ᵥ (feature *ᵥ g y) = 0) :
    Disjoint (Submodule.span ℚ (Set.range f)) (Submodule.span ℚ (Set.range g)) := by
  let T := (feature (ι := ι)).mulVecLin
  have orthogonal (u v : (ι → Bool) → ℚ)
      (hu : u ∈ Submodule.span ℚ (Set.range f)) (hv : v ∈ Submodule.span ℚ (Set.range g)) :
      T u ⬝ᵥ T v = 0 := by
    induction hu, hv using Submodule.span_induction₂ with
    | mem_mem u v hu hv =>
      obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      exact h x y
    | zero_left => simp [map_zero, zero_dotProduct]
    | zero_right => simp [map_zero, dotProduct_zero]
    | add_left u₁ u₂ v _ _ _ h₁ h₂ =>
      rw [map_add, add_dotProduct, h₁, h₂, add_zero]
    | add_right u v₁ v₂ _ _ _ h₁ h₂ =>
      rw [map_add, dotProduct_add, h₁, h₂, add_zero]
    | smul_left a u v _ _ huv =>
      rw [map_smul, smul_dotProduct, huv, smul_zero]
    | smul_right a u v _ _ huv =>
      rw [map_smul, dotProduct_smul, huv, smul_zero]
  refine Submodule.disjoint_def.mpr fun u hu hv => ?_
  have hTu : T u = 0 := dotProduct_self_eq_zero.mp (orthogonal u u hu hv)
  funext x
  rw [← feature_recovers u x]
  exact congrFun hTu _

private lemma independent_on_support {α J : Type} [Fintype J] {A : Set α}
    {v : J → α → ℚ} (hv : LinearIndependent ℚ v)
    (hs : ∀ j x, x ∉ A → v j x = 0) :
    LinearIndependent ℚ (fun j (x : A) => v j x.val) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc =>
    Fintype.linearIndependent_iff.mp hv c ?_
  funext x
  by_cases hx : x ∈ A
  · simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hc ⟨x, hx⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, hs _ _ hx, smul_zero, Finset.sum_const_zero,
      Pi.zero_apply]

private lemma bit_eq_of_not_ne {x y : Bool} (h : (!y) ≠ x) : y = x := by
  cases x <;> cases y <;> simp_all

private lemma card_le_of_certificates (X A B : Set (ι → Bool)) (S : X → Set ι)
    (hA : ∀ (x : X) z, (∀ i ∈ S x, z i = x.val i) → z ∈ A)
    (hB : ∀ (x : X) z, (∀ i ∉ S x, z i = x.val i) → z ∈ B) :
    X.ncard ≤ {x | x ∈ A ∧ (fun i => !x i) ∈ B}.ncard := by
  classical
  let C : Set (ι → Bool) := {x | x ∈ A ∧ (fun i => !x i) ∈ B}
  let Y := A \ C
  let f (x : X) (z : ι → Bool) : ℚ := (certVector (S x) x.val z : ℚ)
  let g (y : Y) : (ι → Bool) → ℚ := Pi.single y.val 1
  have hf : LinearIndependent ℚ f := certVector_independent S
  have hg : LinearIndependent ℚ g := by
    simpa only [Function.comp_def, Pi.basisFun_apply] using
      (Pi.basisFun ℚ (ι → Bool)).linearIndependent.comp (Subtype.val : Y → ι → Bool)
        Subtype.val_injective
  -- The kernel sends each certificate vector to a function supported where the flip lies in B.
  have hfg : ∀ x y, (feature *ᵥ f x) ⬝ᵥ (feature *ᵥ g y) = 0 := by
    intro x y
    rw [feature_dot]
    simp only [g, single_dotProduct, one_mul]
    have hnB : (fun i => !y.val i) ∉ B := fun hy => y.property.2 ⟨y.property.1, hy⟩
    have hn : ¬ ∀ i ∉ S x, (!y.val i) = x.val i := fun h => hnB (hB x _ h)
    push Not at hn
    obtain ⟨i, hi, hne⟩ := hn
    exact kernel_mulVec_cert_eq_zero hi (bit_eq_of_not_ne hne)
  have hv := hf.sum_type hg (feature_disjoint_spans hfg)
  have hsupport (j : X ⊕ Y) (z : ι → Bool) (hz : z ∉ A) :
      Sum.elim f g j z = 0 := by
    cases j with
    | inl x =>
      change (certVector (S x) x.val z : ℚ) = 0
      rw [certVector_apply_of_not_mem (fun h => hz (hA x z h)), Int.cast_zero]
    | inr y =>
      have hne : z ≠ y.val := fun h => hz (h ▸ y.property.1)
      change g y z = 0
      simp [g, hne]
  have hcard := (independent_on_support hv hsupport).fintype_card_le_finrank
  rw [Fintype.card_sum, Module.finrank_fintype_fun_eq_card] at hcard
  simp only [Set.fintypeCard_eq_ncard] at hcard
  have hpartition : Y.ncard + C.ncard = A.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (fun _ hx => hx.1)
  change X.ncard ≤ C.ncard
  omega

/-- Reimer's inequality for arbitrary events on the uniform Boolean cube. -/
public theorem reimerCube : ReimerCube.Stmt := by
  classical
  intro n A B
  refine card_le_of_certificates _ A B (fun x => Classical.choose x.property) ?_ ?_
  · exact fun x => (Classical.choose_spec x.property).1
  · exact fun x => (Classical.choose_spec x.property).2

end KPZ.Foundations
