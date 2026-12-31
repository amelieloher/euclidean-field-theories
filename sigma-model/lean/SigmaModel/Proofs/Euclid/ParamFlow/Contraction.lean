module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Contraction of one coordinate per block of a finite partition.
Reindexing identities for the differentiated drift, P2:L2627–2633. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open Finset

noncomputable section

variable {B I : Type} [DecidableEq B] [Fintype I]

/-- Evaluate a list-symmetric tensor on coordinate choices and contract each slot
against its block weight. -/
def blockContract (Q : Finset B) (g : List I → ℝ) (w : B → I → ℝ) : ℝ :=
  ∑ C : Q → I, g (Q.attach.toList.map C) * ∏ b : Q, w b (C b)

theorem blockContract_congr (Q : Finset B) {g g' : List I → ℝ} {w w' : B → I → ℝ}
    (hg : ∀ l, g l = g' l) (hw : ∀ b ∈ Q, ∀ i, w b i = w' b i) :
    blockContract Q g w = blockContract Q g' w' := by
  unfold blockContract
  apply sum_congr rfl
  intro C _
  rw [hg]
  congr 1
  apply prod_congr rfl
  intro b _
  exact hw b b.2 (C b)

theorem blockContract_add (Q : Finset B) (g g' : List I → ℝ) (w : B → I → ℝ) :
    blockContract Q (fun l => g l + g' l) w =
      blockContract Q g w + blockContract Q g' w := by
  simp only [blockContract,add_mul,sum_add_distrib]

theorem blockContract_sum {A : Type} [Fintype A] (Q : Finset B)
    (g : A → List I → ℝ) (w : B → I → ℝ) :
    blockContract Q (fun l => ∑ a, g a l) w = ∑ a, blockContract Q (g a) w := by
  simp only [blockContract,sum_mul]
  exact sum_comm

theorem blockContract_mul (Q : Finset B) (g : List I → ℝ) (w : B → I → ℝ) (r : ℝ) :
    blockContract Q (fun l => g l * r) w = blockContract Q g w * r := by
  simp only [blockContract,sum_mul]
  apply sum_congr rfl
  intro C _
  ring

/-- Split the coordinate of one new element off an assignment. -/
def assignmentInsertEquiv {Q : Finset B} {b : B} (hb : b ∉ Q) :
    (↥(insert b Q) → I) ≃ I × (Q → I) where
  toFun C := (C ⟨b,mem_insert_self _ _⟩,fun j => C ⟨j,mem_insert_of_mem j.2⟩)
  invFun C := fun j => if h : j.val = b then C.1
    else C.2 ⟨j, (mem_insert.mp j.2).resolve_left h⟩
  left_inv C := by
    funext j
    by_cases h : j.val = b
    · simp only [dite_eq_left h]
      congr 1
      exact Subtype.ext h.symm
    · simp [h]
  right_inv C := by
    apply Prod.ext
    · simp
    · funext j
      simp [show j.val ≠ b from fun h => hb (h ▸ j.2)]

omit [Fintype I] in
theorem assignment_list_insert {Q : Finset B} {b : B} (hb : b ∉ Q)
    (C : ↥(insert b Q) → I) :
    ((insert b Q).attach.toList.map C).Perm
      (C ⟨b,mem_insert_self _ _⟩ ::
        Q.attach.toList.map (fun (j : ↥Q) => C ⟨j.val,mem_insert_of_mem j.2⟩)) := by
  let e : Q → ↥(insert b Q) := fun j => ⟨j,mem_insert_of_mem j.2⟩
  have hi : Function.Injective e := fun x y h =>
    Subtype.ext (congrArg (fun z : ↥(insert b Q) => z.val) h)
  have hp : (insert b Q).attach.toList.Perm
      (⟨b,mem_insert_self _ _⟩ :: Q.attach.toList.map e) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) _).mpr
    · intro j
      simp only [mem_toList,mem_attach,true_iff,List.mem_cons,List.mem_map]
      rcases mem_insert.mp j.2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr ⟨⟨j,h⟩,trivial,Subtype.ext rfl⟩
    · rw [List.nodup_cons]
      refine ⟨?_,(nodup_toList _).map hi⟩
      intro h
      obtain ⟨j,_,h⟩ := List.mem_map.mp h
      exact hb ((show j.val = b from congrArg (fun z : ↥(insert b Q) => z.val) h) ▸ j.2)
  simpa only [List.map_cons,List.map_map,Function.comp_def,e] using hp.map C

theorem blockContract_insert {Q : Finset B} {b : B} (hb : b ∉ Q)
    (g : List I → ℝ) (hg : ∀ l l', l.Perm l' → g l = g l') (w : B → I → ℝ) :
    blockContract (insert b Q) g w =
      ∑ i, blockContract Q (fun l => g (i :: l)) w * w b i := by
  classical
  unfold blockContract
  simp only [sum_mul]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (assignmentInsertEquiv hb)
  intro C
  have hp := hg _ _ (assignment_list_insert hb C)
  rw [hp]
  have hprod : (∏ j : ↥(insert b Q), w j (C j)) =
      w b (C ⟨b,mem_insert_self _ _⟩) *
        ∏ j : Q, w j (C ⟨j,mem_insert_of_mem j.2⟩) := by
    let f : Option ↥Q → ℝ := fun x => x.elim (w b (C ⟨b,mem_insert_self _ _⟩))
      (fun j => w j (C ⟨j,mem_insert_of_mem j.2⟩))
    have he : (∏ x, f x) = _ := Fintype.prod_option f
    change (∏ j : ↥(insert b Q), w j (C j)) = f none * ∏ j, f (some j)
    rw [← he]
    apply Fintype.prod_equiv (subtypeInsertEquivOption hb)
    intro j
    cases h : subtypeInsertEquivOption hb j with
    | none =>
        have hh := congrArg (subtypeInsertEquivOption hb).symm h
        rw [Equiv.symm_apply_apply] at hh
        change j = ⟨b,mem_insert_self b Q⟩ at hh
        subst j
        rfl
    | some j' =>
        have hh := congrArg (subtypeInsertEquivOption hb).symm h
        rw [Equiv.symm_apply_apply] at hh
        change j = ⟨j',mem_insert_of_mem j'.2⟩ at hh
        subst j
        rfl
  rw [hprod]
  simp only [assignmentInsertEquiv,Equiv.coe_fn_mk]
  ring

/-- Replacing one block and its weight preserves the contraction. -/
theorem blockContract_replace {Q : Finset B} {b b' : B} (hb : b ∈ Q)
    (hb' : b' ∉ Q.erase b) (g : List I → ℝ)
    (hg : ∀ l l', l.Perm l' → g l = g l') (w w' : B → I → ℝ)
    (hw : ∀ j ∈ Q.erase b, ∀ i, w j i = w' j i)
    (hnew : ∀ i, w b i = w' b' i) :
    blockContract Q g w = blockContract (insert b' (Q.erase b)) g w' := by
  conv_lhs => rw [← insert_erase hb]
  rw [blockContract_insert (notMem_erase _ _) g hg, blockContract_insert hb' g hg]
  apply sum_congr rfl
  intro i _
  rw [blockContract_congr (Q.erase b) (fun _ => rfl) hw,hnew]

@[simp] theorem blockContract_empty (g : List I → ℝ) (w : B → I → ℝ) :
    blockContract ∅ g w = g [] := by
  classical
  unfold blockContract
  simp

theorem blockContract_singleton (b : B) (g : List I → ℝ)
    (hg : ∀ l l', l.Perm l' → g l = g l') (w : B → I → ℝ) :
    blockContract {b} g w = ∑ i, g [i] * w b i := by
  rw [← insert_empty_eq, blockContract_insert (notMem_empty _) g hg]
  simp

end

end SigmaModel.EuclidParamFlowTools
