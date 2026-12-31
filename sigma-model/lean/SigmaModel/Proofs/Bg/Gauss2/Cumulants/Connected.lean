module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Connected partitions of grouped factors

Decomposition used in `LeonovShiryaev` at L6549–6554.
Adapted from the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/Connected.lean`.

-/

public section

open Finset


namespace SigmaModel.Bg.Cumulants

variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J] (β : I → J)

/-- The variables whose groups belong to a specified set. -/
@[expose] def groupFiber (A : Finset J) : Finset I := univ.filter (fun i => β i ∈ A)

omit [DecidableEq I] in
private theorem mem_groupFiber (i : I) (A : Finset J) :
    i ∈ groupFiber β A ↔ β i ∈ A := by simp [groupFiber]

omit [DecidableEq I] in
private theorem fiber_mono : Monotone (groupFiber β) := fun A B h i hi =>
  (mem_groupFiber β i B).mpr (h ((mem_groupFiber β i A).mp hi))

omit [DecidableEq I] in
private theorem fiber_disjoint {A B : Finset J} (h : Disjoint A B) :
    Disjoint (groupFiber β A) (groupFiber β B) := by
  rw [disjoint_left] at h ⊢
  exact fun i hi hj => h ((mem_groupFiber β i A).mp hi) ((mem_groupFiber β i B).mp hj)

/-- Membership in a closed group set is constant on each variable block. -/
private def ClosedOver {A : Finset J} (π : Finpartition (groupFiber β A)) (G : Finset J) : Prop :=
  ∀ C ∈ π.parts, ∀ i ∈ C, ∀ j ∈ C, β i ∈ G ↔ β j ∈ G

/-- A partition of the variables over a set of groups connects those groups
if every closed subset of groups is empty or the whole set. -/
private def FiberConnected {A : Finset J} (π : Finpartition (groupFiber β A)) : Prop :=
  ∀ G ⊆ A, ClosedOver β π G → G = ∅ ∨ G = A

private def groupRelation {A : Finset J} (π : Finpartition (groupFiber β A)) : Setoid J where
  r j k := ∀ G, ClosedOver β π G → (j ∈ G ↔ k ∈ G)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h G hG => (h G hG).symm,
    fun h h' G hG => (h G hG).trans (h' G hG)⟩

private noncomputable def components {A : Finset J}
    (π : Finpartition (groupFiber β A)) : Finpartition A := by
  classical
  exact Finpartition.ofSetSetoid (groupRelation β π) A

private theorem mem_component {A : Finset J} (π : Finpartition (groupFiber β A)) (j k : J) :
    k ∈ (components β π).part j ↔
      j ∈ A ∧ k ∈ A ∧ ∀ G, ClosedOver β π G → (j ∈ G ↔ k ∈ G) := by
  classical
  exact Finpartition.mem_part_ofSetSetoid_iff_rel A

private def LiesOver {A : Finset J} (π : Finpartition (groupFiber β A))
    (P : Finpartition A) : Prop :=
  ∀ C ∈ π.parts, ∃ B ∈ P.parts, C ⊆ groupFiber β B

private theorem liesOver_components {A : Finset J} (π : Finpartition (groupFiber β A)) :
    LiesOver β π (components β π) := by
  intro C hC
  obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hC
  have hm (j : I) (hj : j ∈ C) : β j ∈ A := (mem_groupFiber β j A).mp (π.le hC hj)
  refine ⟨(components β π).part (β i), (components β π).part_mem.mpr (hm i hi), ?_⟩
  intro j hj
  apply (mem_groupFiber β j _).mpr
  exact (mem_component β π (β i) (β j)).mpr ⟨hm i hi, hm j hj, fun G hG => hG C hC i hi j hj⟩

private theorem restrict_parts_of_liesOver {A : Finset J}
    {π : Finpartition (groupFiber β A)} {P : Finpartition A} (hπ : LiesOver β π P)
    (B : P.parts) :
    (π.restrict (fiber_mono β (P.le B.property))).parts =
      π.parts.filter (fun C => C ⊆ groupFiber β B.val) := by
  rw [Finpartition.parts_restrict]
  ext C
  simp only [mem_erase, mem_image, mem_filter]
  constructor
  · rintro ⟨hC, D, hD, rfl⟩
    obtain ⟨B', hB', hD'⟩ := hπ D hD
    by_cases h : B' = B.val
    · subst B'
      rw [inf_eq_left.mpr hD']
      exact ⟨hD, hD'⟩
    · have hdis := (fiber_disjoint β (P.disjoint hB' B.property h)).mono_left hD'
      exact (hC hdis.eq_bot).elim
  · rintro ⟨hC, hCB⟩
    exact ⟨π.ne_bot hC, C, hC, inf_eq_left.mpr hCB⟩

private theorem closed_of_liesOver {A : Finset J}
    {π : Finpartition (groupFiber β A)} {P : Finpartition A} (hπ : LiesOver β π P)
    (B : P.parts) : ClosedOver β π B.val := by
  intro C hC i hi j hj
  obtain ⟨B', hB', h⟩ := hπ C hC
  by_cases he : B' = B.val
  · subst B'
    exact iff_of_true ((mem_groupFiber β i _).mp (h hi)) ((mem_groupFiber β j _).mp (h hj))
  · have hd := disjoint_left.mp (P.disjoint hB' B.property he)
    exact iff_of_false (hd ((mem_groupFiber β i _).mp (h hi)))
      (hd ((mem_groupFiber β j _).mp (h hj)))

private theorem component_connected {A : Finset J}
    (π : Finpartition (groupFiber β A)) (B : (components β π).parts) :
    FiberConnected β (π.restrict (fiber_mono β ((components β π).le B.property))) := by
  intro G hGB hG
  rcases G.eq_empty_or_nonempty with h | ⟨j, hj⟩
  · exact Or.inl h
  have hl := liesOver_components β π
  have hclosed : ClosedOver β π G := by
    intro C hC i hi k hk
    obtain ⟨B', hB', hsub⟩ := hl C hC
    by_cases he : B' = B.val
    · subst B'
      have hCr : C ∈ (π.restrict (fiber_mono β ((components β π).le B.property))).parts := by
        rw [restrict_parts_of_liesOver β hl B]
        exact mem_filter.mpr ⟨hC, hsub⟩
      exact hG C hCr i hi k hk
    · have hd := disjoint_left.mp ((components β π).disjoint hB' B.property he)
      exact iff_of_false (fun h => hd ((mem_groupFiber β i _).mp (hsub hi)) (hGB h))
        (fun h => hd ((mem_groupFiber β k _).mp (hsub hk)) (hGB h))
  right
  refine hGB.antisymm fun k hk => ?_
  have hpart : (components β π).part j = B.val :=
    (components β π).part_eq_of_mem B.property (hGB hj)
  have he := (mem_component β π j k).mp (hpart ▸ hk)
  exact (he.2.2 G hclosed).mp hj

private theorem components_eq {A : Finset J}
    {π : Finpartition (groupFiber β A)} {P : Finpartition A} (hπ : LiesOver β π P)
    (hconn : ∀ B : P.parts,
      FiberConnected β (π.restrict (fiber_mono β (P.le B.property)))) :
    components β π = P := by
  apply le_antisymm
  · intro D hD
    obtain ⟨j, hj⟩ := (components β π).nonempty_of_mem_parts hD
    have hjA := (components β π).le hD hj
    let B : P.parts := ⟨P.part j, P.part_mem.mpr hjA⟩
    refine ⟨B, B.property, fun k hk => ?_⟩
    have hpart : (components β π).part j = D := (components β π).part_eq_of_mem hD hj
    have he := (mem_component β π j k).mp (hpart ▸ hk)
    exact (he.2.2 B (closed_of_liesOver β hπ B)).mp (P.mem_part hjA)
  · intro B hB
    obtain ⟨j, hj⟩ := P.nonempty_of_mem_parts hB
    have hjA := P.le hB hj
    refine ⟨(components β π).part j, (components β π).part_mem.mpr hjA, fun k hk => ?_⟩
    apply (mem_component β π j k).mpr
    refine ⟨hjA, P.le hB hk, fun G hG => ?_⟩
    have hclosed : ClosedOver β (π.restrict (fiber_mono β (P.le hB))) (G ∩ B) := by
      intro C hC i hi k hk
      rw [restrict_parts_of_liesOver β hπ ⟨B, hB⟩, mem_filter] at hC
      simp only [mem_inter, (mem_groupFiber β i B).mp (hC.2 hi),
        (mem_groupFiber β k B).mp (hC.2 hk), and_true]
      exact hG C hC.1 i hi k hk
    rcases hconn ⟨B, hB⟩ (G ∩ B) inter_subset_right hclosed with he | he
    · exact iff_of_false (fun h => notMem_empty j (he ▸ mem_inter.mpr ⟨h, hj⟩))
        (fun h => notMem_empty k (he ▸ mem_inter.mpr ⟨h, hk⟩))
    · have hEq : G ∩ B = B := he
      exact iff_of_true (mem_inter.mp (hEq.symm ▸ hj)).1 (mem_inter.mp (hEq.symm ▸ hk)).1

private theorem fiber_sup {A : Finset J} (P : Finpartition A) :
    (univ : Finset P.parts).sup (fun B => groupFiber β B.val) = groupFiber β A := by
  ext i
  simp only [mem_sup, mem_univ, true_and, mem_groupFiber]
  exact ⟨fun ⟨B, hi⟩ => P.le B.property hi, fun hi => by
    obtain ⟨B, hB, hi⟩ := P.exists_mem hi
    exact ⟨⟨B, hB⟩, hi⟩⟩

private def glue {A : Finset J} (P : Finpartition A)
    (q : ∀ B : P.parts, Finpartition (groupFiber β B.val)) :
    Finpartition (groupFiber β A) :=
  (Finpartition.combine q (Finset.supIndep_iff_pairwiseDisjoint.mpr fun B _ C _ h =>
    fiber_disjoint β (P.disjoint B.property C.property (fun e => h (Subtype.ext e))))).copy
      (fiber_sup β P)

private theorem glue_parts {A : Finset J} (P : Finpartition A)
    (q : ∀ B : P.parts, Finpartition (groupFiber β B.val)) :
    (glue β P q).parts = (univ : Finset P.parts).biUnion (fun B => (q B).parts) := by
  unfold glue
  rw [Finpartition.copy_parts, Finpartition.combine_parts]

private theorem glue_liesOver {A : Finset J} (P : Finpartition A)
    (q : ∀ B : P.parts, Finpartition (groupFiber β B.val)) :
    LiesOver β (glue β P q) P := by
  intro C hC
  rw [glue_parts, mem_biUnion] at hC
  obtain ⟨B, _, hB⟩ := hC
  exact ⟨B, B.property, (q B).le hB⟩

private theorem glue_restrict {A : Finset J} (P : Finpartition A)
    (q : ∀ B : P.parts, Finpartition (groupFiber β B.val)) (B : P.parts) :
    (glue β P q).restrict (fiber_mono β (P.le B.property)) = q B := by
  apply Finpartition.ext
  rw [restrict_parts_of_liesOver β (glue_liesOver β P q) B, glue_parts]
  ext C
  simp only [mem_filter, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨B', hB'⟩, hCB⟩
    have he : B' = B := by
      by_contra hn
      have hd := fiber_disjoint β (P.disjoint B'.property B.property (fun h => hn (Subtype.ext h)))
      exact (q B').ne_empty hB' (disjoint_self.mp (hd.mono ((q B').le hB') hCB))
    subst B'
    exact hB'
  · exact fun h => ⟨⟨B, h⟩, (q B).le h⟩

private theorem restrict_glue {A : Finset J} {P : Finpartition A}
    {π : Finpartition (groupFiber β A)} (hπ : LiesOver β π P) :
    glue β P (fun B => π.restrict (fiber_mono β (P.le B.property))) = π := by
  apply Finpartition.ext
  rw [glue_parts]
  ext C
  simp only [mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨B, hB⟩
    rw [restrict_parts_of_liesOver β hπ B, mem_filter] at hB
    exact hB.1
  · intro hC
    obtain ⟨B, hB, hCB⟩ := hπ C hC
    refine ⟨⟨B, hB⟩, ?_⟩
    rw [restrict_parts_of_liesOver β hπ ⟨B, hB⟩]
    exact mem_filter.mpr ⟨hC, hCB⟩

private abbrev ConnectedFamily {A : Finset J} (P : Finpartition A) :=
  ∀ B : P.parts, {q : Finpartition (groupFiber β B.val) // FiberConnected β q}

private noncomputable def encode {A : Finset J} (π : Finpartition (groupFiber β A)) :
    Σ P : Finpartition A, ConnectedFamily β P :=
  ⟨components β π, fun B => ⟨π.restrict (fiber_mono β ((components β π).le B.property)),
    component_connected β π B⟩⟩

private def decode {A : Finset J} (p : Σ P : Finpartition A, ConnectedFamily β P) :
    Finpartition (groupFiber β A) :=
  glue β p.1 (fun B => (p.2 B).val)

private theorem family_heq {A : Finset J} {P Q : Finpartition A}
    (h : P = Q) (p : ConnectedFamily β P) (q : ConnectedFamily β Q)
    (he : ∀ (B : P.parts) (C : Q.parts), B.val = C.val → (p B).val.parts = (q C).val.parts) :
    HEq p q := by
  subst Q
  apply heq_of_eq
  funext B
  exact Subtype.ext (Finpartition.ext (he B B rfl))

private noncomputable def connectedEquiv (A : Finset J) :
    Finpartition (groupFiber β A) ≃ Σ P : Finpartition A, ConnectedFamily β P where
  toFun := encode β
  invFun := decode β
  left_inv π := restrict_glue β (liesOver_components β π)
  right_inv := by
    rintro ⟨P, q⟩
    let π := glue β P (fun B => (q B).val)
    have hπ := glue_liesOver β P (fun B => (q B).val)
    have hg (B : P.parts) : π.restrict (fiber_mono β (P.le B.property)) = (q B).val :=
      glue_restrict β P _ B
    have hP : components β π = P := components_eq β hπ (fun B => by
      rw [hg B]
      exact (q B).property)
    apply Sigma.ext hP
    apply family_heq β hP
    intro B C hBC
    change (π.restrict (fiber_mono β ((components β π).le B.property))).parts = (q C).val.parts
    have he (D D' : Finset J) (hD : D ⊆ A) (hD' : D' ⊆ A) (h : D = D') :
        (π.restrict (fiber_mono β hD)).parts = (π.restrict (fiber_mono β hD')).parts := by
      subst D'
      rfl
    exact (he _ _ ((components β π).le B.property) (P.le C.property) hBC).trans
      (congrArg Finpartition.parts (hg C))

section Products

variable {R : Type*} [CommSemiring R]

private theorem glue_prod {A : Finset J} (P : Finpartition A)
    (q : ∀ B : P.parts, Finpartition (groupFiber β B.val)) (K : Finset I → R) :
    (∏ C ∈ (glue β P q).parts, K C) = ∏ B : P.parts, ∏ C ∈ (q B).parts, K C := by
  rw [glue_parts, Finset.prod_biUnion]
  intro B _ C _ hBC
  apply disjoint_left.mpr
  intro D hD hD'
  have hdis := fiber_disjoint β (P.disjoint B.property C.property (fun e => hBC (Subtype.ext e)))
  exact (q B).ne_empty hD (disjoint_self.mp (hdis.mono ((q B).le hD) ((q C).le hD')))

/-- Sum over connected partitions of the variables above the groups in a set. -/
noncomputable def connectedSum (K : Finset I → R) (A : Finset J) : R := by
  classical
  exact ∑ q : {π : Finpartition (groupFiber β A) // FiberConnected β π},
    ∏ C ∈ q.val.parts, K C

/-- Summing over all partitions is equivalent to taking a partition of the
groups and a connected partition above each block of groups. -/
theorem sum_partition_connectedSum (K : Finset I → R) (A : Finset J) :
    (∑ π : Finpartition (groupFiber β A), ∏ C ∈ π.parts, K C) =
      ∑ P : Finpartition A, ∏ B ∈ P.parts, connectedSum β K B := by
  classical
  calc
    _ = ∑ p : (Σ P : Finpartition A, ConnectedFamily β P),
        ∏ C ∈ (decode β p).parts, K C := by
      exact Fintype.sum_equiv (connectedEquiv β A) _ _ (fun π => by
        change _ = ∏ C ∈ (decode β (encode β π)).parts, K C
        rw [show decode β (encode β π) = π from (connectedEquiv β A).left_inv π])
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro P _
      simp_rw [decode, glue_prod, connectedSum]
      rw [← Fintype.prod_sum (fun (B : P.parts)
        (q : {π : Finpartition (groupFiber β B.val) // FiberConnected β π}) =>
          ∏ C ∈ q.val.parts, K C)]
      rw [univ_eq_attach]
      exact prod_attach P.parts (fun B =>
        ∑ q : {π : Finpartition (groupFiber β B) // FiberConnected β π}, ∏ C ∈ q.val.parts, K C)

end Products

private theorem closedOver_iff {A : Finset J} {π : Finpartition (groupFiber β A)} (G : Finset J) :
    ClosedOver β π G ↔
      ∀ C ∈ π.parts, (∀ i ∈ C, β i ∈ G) ∨ ∀ i ∈ C, β i ∉ G := by
  constructor
  · intro h C hC
    by_cases hmem : ∃ i ∈ C, β i ∈ G
    · obtain ⟨i, hi, hiG⟩ := hmem
      exact Or.inl (fun j hj => (h C hC i hi j hj).mp hiG)
    · exact Or.inr fun i hi hiG => hmem ⟨i, hi, hiG⟩
  · intro h C hC i hi j hj
    exact (h C hC).elim (fun h => iff_of_true (h i hi) (h j hj))
      (fun h => iff_of_false (h i hi) (h j hj))

open Classical in
/-- For the full set of groups, the connected sum is the sum with the
connectivity filter used in the Leonov–Shiryaev statement. -/
theorem connectedSum_univ {R : Type*} [CommSemiring R] {n l : ℕ}
    (β : Fin n → Fin l) (K : Finset (Fin n) → R) :
    connectedSum β K univ =
      ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin n)))).filter
        (fun π => ConnectsGroups β π), ∏ C ∈ π.parts, K C := by
  classical
  have he : groupFiber β (univ : Finset (Fin l)) = univ := by simp [groupFiber]
  let e : Finpartition (groupFiber β (univ : Finset (Fin l))) ≃
      Finpartition (univ : Finset (Fin n)) :=
    ⟨fun P => P.copy he, fun P => P.copy he.symm, fun P => Finpartition.ext rfl,
      fun P => Finpartition.ext rfl⟩
  have hc (P : Finpartition (groupFiber β (univ : Finset (Fin l)))) :
      FiberConnected β P ↔ ConnectsGroups β (e P) := by
    simp only [FiberConnected, ClosedOver, ConnectsGroups, subset_univ, true_implies]
    constructor
    · intro h G hG
      exact h G ((closedOver_iff β G).mpr hG)
    · intro h G hG
      exact h G ((closedOver_iff β G).mp hG)
  let e' : {π : Finpartition (groupFiber β (univ : Finset (Fin l))) // FiberConnected β π} ≃
      {π : Finpartition (univ : Finset (Fin n)) // ConnectsGroups β π} :=
    ⟨fun P => ⟨e P.val, (hc P.val).mp P.property⟩,
      fun P => ⟨e.symm P.val, (hc (e.symm P.val)).mpr (by
        rw [e.apply_symm_apply]
        exact P.property)⟩,
      fun P => Subtype.ext (e.left_inv P.val), fun P => Subtype.ext (e.right_inv P.val)⟩
  unfold connectedSum
  rw [← Finset.sum_subtype_eq_sum_filter
    (fun P : Finpartition (univ : Finset (Fin n)) => ∏ C ∈ P.parts, K C)]
  have hu : (univ : Finset (Finpartition (univ : Finset (Fin n)))).subtype
      (ConnectsGroups β) = univ := by ext; simp
  rw [hu]
  exact Fintype.sum_equiv e' _ _ (fun _ => rfl)

end SigmaModel.Bg.Cumulants
