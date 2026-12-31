module

public import SigmaModel.Proofs.Mob.RadialReduction.MergeGeometry
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Finite clusters of prediction factors
L5194 and L5220. Merging charges the larger window to the number of original
tensor slots. Each centre is an original factor's centre.
-/

public section

namespace SigmaModel.MobRadialReduction

open Finset

/-- A group of factors and the original factor selected as its centre. -/
abbrev FactorGroup (ι : Type) := Finset ι × ι

/-- The allowed radius of a group, before a prediction. -/
def groupRadius {ι : Type} (w : ι → ℕ) (r : ℕ) (C : FactorGroup ι) : ℕ :=
  24^(∑ x ∈ C.1, w x) * r

theorem groupRadius_one {ι : Type} (r : ℕ) (C : FactorGroup ι) :
    groupRadius (fun _ => 1) r C = 24^C.1.card * r := by
  simp [groupRadius]

/-- The partition and containment data for an intermediate list of groups. -/
structure GroupsCover {ι : Type} [DecidableEq ι] (s : Finset ι)
    (o : ι → Lattice) (w : ι → ℕ) (r : ℕ) (A : Finset (FactorGroup ι)) : Prop where
  anchor : ∀ C ∈ A, C.2 ∈ C.1
  subset : ∀ C ∈ A, C.1 ⊆ s
  covers : ∀ x ∈ s, ∃ C ∈ A, x ∈ C.1
  disjoint : ∀ C ∈ A, ∀ D ∈ A, C ≠ D → Disjoint C.1 D.1
  contains : ∀ C ∈ A, ∀ x ∈ C.1,
    spinWindow (o x) (24^(w x)*r) ⊆ spinWindow (o C.2) (groupRadius w r C)

private theorem window_mono (o : Lattice) {r s : ℕ} (h : r ≤ s) :
    spinWindow o r ⊆ spinWindow o s := by
  intro x hx
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro μ
  have he : (r : ℤ) ≤ s := by exact_mod_cast h
  obtain ⟨h₁,h₂⟩ := hx μ
  omega

private theorem group_weight_pos {ι : Type} [DecidableEq ι] {w : ι → ℕ}
    (hw : ∀ x, 1 ≤ w x) (C : FactorGroup ι) (hC : C.2 ∈ C.1) :
    1 ≤ ∑ x ∈ C.1, w x :=
  (hw C.2).trans (Finset.single_le_sum (fun x _ => Nat.zero_le (w x)) hC)

private theorem merge_budget {ι : Type} [DecidableEq ι] (w : ι → ℕ) (r : ℕ)
    (hw : ∀ x, 1 ≤ w x) (C D : FactorGroup ι)
    (hC : C.2 ∈ C.1) (hD : D.2 ∈ D.1) (hcd : Disjoint C.1 D.1) :
    12*(groupRadius w r C+groupRadius w r D) ≤ groupRadius w r (C.1 ∪ D.1,C.2) := by
  unfold groupRadius
  simp only [Finset.sum_union hcd]
  have h := Nat.mul_le_mul_right r
    (merge_radius_budget (group_weight_pos hw C hC) (group_weight_pos hw D hD))
  rw [← Nat.add_mul, ← Nat.mul_assoc]
  exact h

/-- Merging two neighbouring groups preserves the partition and all input windows. -/
theorem GroupsCover.merge {ι : Type} [DecidableEq ι]
    {s : Finset ι} {o : ι → Lattice} {w : ι → ℕ} {r : ℕ}
    {A : Finset (FactorGroup ι)} (hA : GroupsCover s o w r A)
    (hw : ∀ x, 1 ≤ w x) {C D : FactorGroup ι} (hC : C ∈ A) (hD : D ∈ A) (hne : C ≠ D)
    (hclose : o D.2 ∈ spinWindow (o C.2) (10*(groupRadius w r C+groupRadius w r D))) :
    GroupsCover s o w r (insert (C.1 ∪ D.1,C.2) ((A.erase C).erase D)) := by
  let E : FactorGroup ι := (C.1 ∪ D.1,C.2)
  let B := (A.erase C).erase D
  have hCD := hA.disjoint C hC D hD hne
  have hB (F : FactorGroup ι) (hF : F ∈ B) : F ∈ A ∧ F ≠ C ∧ F ≠ D := by
    simp only [B, mem_erase] at hF
    exact ⟨hF.2.2,hF.2.1,hF.1⟩
  have hEU : E.1 = C.1 ∪ D.1 := rfl
  have hEanchor : E.2 ∈ E.1 := mem_union_left _ (hA.anchor C hC)
  have hEdis (F : FactorGroup ι) (hF : F ∈ B) : Disjoint E.1 F.1 := by
    rw [hEU, disjoint_union_left]
    exact ⟨hA.disjoint C hC F (hB F hF).1 (hB F hF).2.1.symm,
      hA.disjoint D hD F (hB F hF).1 (hB F hF).2.2.symm⟩
  have hEcontain : ∀ x ∈ E.1, spinWindow (o x) (24^(w x)*r) ⊆
      spinWindow (o E.2) (groupRadius w r E) := by
    intro x hx
    have hmerged := (merge_window hclose).trans (window_mono _
      (merge_budget w r hw C D (hA.anchor C hC) (hA.anchor D hD) hCD))
    rcases mem_union.mp hx with hx | hx
    · exact (hA.contains C hC x hx).trans (subset_union_left.trans hmerged)
    · exact (hA.contains D hD x hx).trans (subset_union_right.trans hmerged)
  change GroupsCover s o w r (insert E B)
  constructor
  · intro F hF
    rcases mem_insert.mp hF with rfl | hF
    · exact hEanchor
    · exact hA.anchor F (hB F hF).1
  · intro F hF
    rcases mem_insert.mp hF with rfl | hF
    · exact union_subset (hA.subset C hC) (hA.subset D hD)
    · exact hA.subset F (hB F hF).1
  · intro x hx
    obtain ⟨F,hF,hxF⟩ := hA.covers x hx
    by_cases hFC : F = C
    · exact ⟨E,mem_insert_self _ _,mem_union_left _ (hFC ▸ hxF)⟩
    by_cases hFD : F = D
    · exact ⟨E,mem_insert_self _ _,mem_union_right _ (hFD ▸ hxF)⟩
    exact ⟨F,mem_insert_of_mem (by simp [B,hFC,hFD,hF]),hxF⟩
  · intro F hF G hG hFG
    rcases mem_insert.mp hF with rfl | hF
    · rcases mem_insert.mp hG with rfl | hG
      · contradiction
      · exact hEdis G hG
    · rcases mem_insert.mp hG with rfl | hG
      · exact (hEdis F hF).symm
      · exact hA.disjoint F (hB F hF).1 G (hB G hG).1 hFG
  · intro F hF
    rcases mem_insert.mp hF with rfl | hF
    · exact hEcontain
    · exact hA.contains F (hB F hF).1

/-- The finite merging algorithm terminates. Additional data about a partition may
be carried through each merger by supplying its preservation rule. -/
theorem GroupsCover.exists_separated {ι : Type} [DecidableEq ι]
    {s : Finset ι} {o : ι → Lattice} {w : ι → ℕ} {r : ℕ}
    (hw : ∀ x, 1 ≤ w x) {A : Finset (FactorGroup ι)} (hA : GroupsCover s o w r A)
    (P : Finset (FactorGroup ι) → Prop) (hP : P A)
    (hmerge : ∀ B, GroupsCover s o w r B → P B →
      ∀ C ∈ B, ∀ D ∈ B, C ≠ D →
        o D.2 ∈ spinWindow (o C.2) (10*(groupRadius w r C+groupRadius w r D)) →
        P (insert (C.1 ∪ D.1,C.2) ((B.erase C).erase D))) :
    ∃ B, GroupsCover s o w r B ∧ P B ∧
      ∀ C ∈ B, ∀ D ∈ B, C ≠ D →
        o D.2 ∉ spinWindow (o C.2) (10*(groupRadius w r C+groupRadius w r D)) := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases hsep : ∀ C ∈ A, ∀ D ∈ A, C ≠ D →
        o D.2 ∉ spinWindow (o C.2) (10*(groupRadius w r C+groupRadius w r D))
    · exact ⟨A,hA,hP,hsep⟩
    push Not at hsep
    obtain ⟨C,hC,D,hD,hne,hclose⟩ := hsep
    let B := insert (C.1 ∪ D.1,C.2) ((A.erase C).erase D)
    have hB := hA.merge hw hC hD hne hclose
    have hPB := hmerge A hA hP C hC D hD hne hclose
    have hD' : D ∈ A.erase C := mem_erase.mpr ⟨hne.symm,hD⟩
    have hcardD : ((A.erase C).erase D).card + 1 = (A.erase C).card :=
      card_erase_add_one hD'
    have hcardC : (A.erase C).card + 1 = A.card := card_erase_add_one hC
    have hle : B.card ≤ ((A.erase C).erase D).card + 1 := card_insert_le _ _
    exact ih B.card (by omega) hB hPB rfl

/-- Initially each factor is a one-element group. -/
theorem singleton_cover {ι : Type} [DecidableEq ι] (s : Finset ι)
    (o : ι → Lattice) (w : ι → ℕ) (r : ℕ) :
    GroupsCover s o w r (s.image fun x => ({x},x)) := by
  constructor
  · intro C hC
    obtain ⟨x,_,rfl⟩ := mem_image.mp hC
    simp
  · intro C hC
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hC
    simpa using hx
  · intro x hx
    exact ⟨({x},x),mem_image.mpr ⟨x,hx,rfl⟩,mem_singleton_self _⟩
  · intro C hC D hD hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hC
    obtain ⟨y,_,rfl⟩ := mem_image.mp hD
    simpa using fun h : x = y => hne (by simp [h])
  · intro C hC x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hC
    simp only [mem_singleton] at hx
    subst x
    simp [groupRadius]

end SigmaModel.MobRadialReduction
