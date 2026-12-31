module

public import SigmaModel.Proofs.Loc.Partition.EdgeGrouping

/-! The region partition identity for `LocCoverPartition` (L2904–L2909). -/

@[expose] public section

noncomputable section

open scoped Classical

local instance (priority := 2000) {X : Type} : DecidableEq X :=
  fun a b => Classical.propDecidable (a = b)

namespace SigmaModel.LocPartitionProof

open Finset SimpleGraph Bg.Polymer.TreeEdges

variable {A Λ : Type} [Fintype A] [Fintype Λ]

def incidenceGraph (inc : Λ → Finset A) : SimpleGraph (A ⊕ Λ) :=
  SimpleGraph.fromRel fun v w => match v, w with
  | .inl a, .inr l => a ∈ inc l
  | _, _ => False

def clashGraph (clash : Λ → Λ → Prop) : SimpleGraph (A ⊕ Λ) :=
  SimpleGraph.fromRel fun v w => match v, w with
  | .inr l, .inr k => clash l k
  | _, _ => False

def componentGraph (inc : Λ → Finset A) (clash : Λ → Λ → Prop) : SimpleGraph (A ⊕ Λ) :=
  incidenceGraph inc ⊔ clashGraph (A := A) clash

def hasIncidences (inc : Λ → Finset A) (D : Finset (A ⊕ Λ)) : Prop :=
  ∀ l ∈ D.toRight, (inc l).Nonempty ∧ inc l ⊆ D.toLeft

def separatedLabels (clash : Λ → Λ → Prop) (D : Finset (A ⊕ Λ)) : Prop :=
  (D.toRight : Set Λ).Pairwise fun l k => ¬ clash l k

def componentMass (inc : Λ → Finset A) (val : Λ → ℝ) (test : A → Finset Λ → ℝ)
    (D : Finset (A ⊕ Λ)) : ℝ :=
  ∏ v ∈ D, match v with
  | .inl a => test a (D.toRight.filter fun l => a ∈ inc l)
  | .inr l => val l

def componentCoeff (inc : Λ → Finset A) (clash : Λ → Λ → Prop)
    (val : Λ → ℝ) (test : A → Finset Λ → ℝ) (D : Finset (A ⊕ Λ)) : ℝ :=
  if D.Nonempty ∧ hasIncidences inc D then
    (signedConnected (componentGraph inc clash) (incidenceGraph inc).edgeFinset D : ℝ) *
      componentMass inc val test D
  else 0

omit [Fintype A] [Fintype Λ] in
theorem incidence_adj (inc : Λ → Finset A) (a : A) (l : Λ) :
    (incidenceGraph inc).Adj (.inl a) (.inr l) ↔ a ∈ inc l := by
  simp [incidenceGraph, SimpleGraph.fromRel_adj]

private theorem optional_eq (inc : Λ → Finset A) (clash : Λ → Λ → Prop)
    (D : Finset (A ⊕ Λ)) :
    within (componentGraph inc clash).edgeFinset D \ within (incidenceGraph inc).edgeFinset D =
      within (clashGraph (A := A) clash).edgeFinset D := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_sdiff, mem_within]
    rw [mem_edgeFinset (G := componentGraph inc clash), mem_edgeFinset (G := incidenceGraph inc),
      mem_edgeFinset (G := clashGraph (A := A) clash)]
    simp only [SimpleGraph.mem_edgeSet, componentGraph, sup_adj, incidenceGraph, clashGraph,
      SimpleGraph.fromRel_adj]
    cases x <;> cases y <;> simp

private theorem noOptional_iff (clash : Λ → Λ → Prop)
    (hsym : ∀ l k, clash l k ↔ clash k l) (D : Finset (A ⊕ Λ)) :
    ¬ (within (clashGraph (A := A) clash).edgeFinset D).Nonempty ↔ separatedLabels clash D := by
  constructor
  · intro h l hl k hk hn hc
    apply h
    refine ⟨s(Sum.inr l, Sum.inr k), mem_within.mpr
      ⟨?_, mem_toRight.mp hl, mem_toRight.mp hk⟩⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, clashGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => hn (Sum.inr.inj h), Or.inl hc⟩
  · intro h
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨he, hx, hy⟩ := mem_within.mp he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, clashGraph,
        SimpleGraph.fromRel_adj] at he
      cases x with
      | inl a => cases y <;> simp at he
      | inr l =>
        cases y with
        | inl a => simp at he
        | inr k =>
          exact h (mem_toRight.mpr hx) (mem_toRight.mpr hy)
            (fun h => he.1 (congrArg Sum.inr h))
            (he.2.elim id (hsym k l).mp)

private theorem edgesStay_iff (inc : Λ → Finset A) {D : Finset (A ⊕ Λ)}
    (hD : hasIncidences inc D) {π : Finset (Finset (A ⊕ Λ))} (hπ : π ∈ locPartitions D) :
    edgesStay (incidenceGraph inc).edgeFinset D π ↔ ∀ C ∈ π, hasIncidences inc C := by
  obtain ⟨_, hdis, _⟩ := mem_partitions.mp hπ
  rw [edgesStay_iff_exists]
  constructor
  · intro h C hC l hl
    have hlD := part_subset hπ hC (mem_toRight.mp hl)
    obtain ⟨hne, hle⟩ := hD l (mem_toRight.mpr hlD)
    refine ⟨hne, fun a ha => ?_⟩
    have he : s(Sum.inl a, Sum.inr l) ∈ (incidenceGraph inc).edgeFinset := by
      simpa [mem_edgeFinset, mem_edgeSet] using (incidence_adj inc a l).mpr ha
    have heD : s(Sum.inl a, Sum.inr l) ∈ within (incidenceGraph inc).edgeFinset D :=
      mem_within.mpr ⟨he, mem_toLeft.mp (hle ha), hlD⟩
    obtain ⟨B, hB, h⟩ := h _ heD
    obtain ⟨_, haB, hlB⟩ := mem_within.mp h
    have hBC : B = C := by
      by_contra hn
      exact Finset.disjoint_left.mp (hdis hB hC hn) hlB (mem_toRight.mp hl)
    exact mem_toLeft.mpr (hBC ▸ haB)
  · intro h e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨he, hx, hy⟩ := mem_within.mp he
      have aux (a : A) (l : Λ) (hl : Sum.inr l ∈ D) (ha : a ∈ inc l) :
          ∃ C ∈ π, s(Sum.inl a, Sum.inr l) ∈ within (incidenceGraph inc).edgeFinset C := by
        rw [← (mem_partitions.mp hπ).2.2] at hl
        obtain ⟨C, hC, hlC⟩ := mem_biUnion.mp hl
        have haC := (h C hC l (mem_toRight.mpr hlC)).2 ha
        exact ⟨C, hC, mem_within.mpr
          ⟨by simpa [mem_edgeFinset, mem_edgeSet] using (incidence_adj inc a l).mpr ha,
            mem_toLeft.mp haC, hlC⟩⟩
      rw [mem_edgeFinset, mem_edgeSet] at he
      cases x <;> cases y
      · simp [incidenceGraph, SimpleGraph.fromRel_adj] at he
      · exact aux _ _ hy ((incidence_adj inc _ _).mp he)
      · rw [Sym2.eq_swap]
        exact aux _ _ hx ((incidence_adj inc _ _).mp he.symm)
      · simp [incidenceGraph, SimpleGraph.fromRel_adj] at he

private theorem sum_hardCore (inc : Λ → Finset A) (clash : Λ → Λ → Prop)
    (hsym : ∀ l k, clash l k ↔ clash k l) (D : Finset (A ⊕ Λ))
    (hD : hasIncidences inc D) :
    (if separatedLabels clash D then 1 else 0 : ℝ) =
      ∑ π ∈ (locPartitions D).filter (fun π => ∀ C ∈ π, hasIncidences inc C),
        ∏ C ∈ π,
          (signedConnected (componentGraph inc clash) (incidenceGraph inc).edgeFinset C : ℝ) := by
  let G := componentGraph inc clash
  let F := (incidenceGraph inc).edgeFinset
  have hF : F ⊆ G.edgeFinset := edgeFinset_mono le_sup_left
  have h := hardCore_edges_by_partition G F D hF
  have hs : (locPartitions D).filter (edgesStay F D) =
      (locPartitions D).filter (fun π => ∀ C ∈ π, hasIncidences inc C) :=
    filter_congr (fun _ hπ => edgesStay_iff inc hD hπ)
  rw [hs] at h
  dsimp only [G, F] at h
  have hiff : (∃ e ∈ within (componentGraph inc clash).edgeFinset D,
      e ∉ within (incidenceGraph inc).edgeFinset D) ↔
      (within (clashGraph (A := A) clash).edgeFinset D).Nonempty := by
    rw [← optional_eq inc clash D]
    exact ⟨fun ⟨e, h₁, h₂⟩ => ⟨e, mem_sdiff.mpr ⟨h₁, h₂⟩⟩,
      fun ⟨e, he⟩ => ⟨e, (mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩⟩
  split at h
  · rename_i he
    have hd : ¬ separatedLabels clash D :=
      fun hsep => (noOptional_iff clash hsym D).mpr hsep (hiff.mp he)
    rw [ite_eq_right hd]
    exact_mod_cast h
  · rename_i he
    have hd : separatedLabels clash D :=
      (noOptional_iff clash hsym D).mp (fun hn => he (hiff.mpr hn))
    rw [ite_eq_left hd]
    exact_mod_cast h

omit [Fintype A] [Fintype Λ] in
private theorem incidences_nonempty_left {inc : Λ → Finset A} {C : Finset (A ⊕ Λ)}
    (hc : hasIncidences inc C) (hne : C.Nonempty) : C.toLeft.Nonempty := by
  obtain ⟨a | l, hv⟩ := hne
  · exact ⟨a, mem_toLeft.mpr hv⟩
  · obtain ⟨⟨a, ha⟩, hle⟩ := hc l (mem_toRight.mpr hv)
    exact ⟨a, hle ha⟩

omit [Fintype A] [Fintype Λ] in
private theorem eq_of_common_incidence {inc : Λ → Finset A}
    {C B : Finset (A ⊕ Λ)} (hC : hasIncidences inc C) (hB : hasIncidences inc B)
    (hd : Disjoint C.toLeft B.toLeft) : Disjoint C B := by
  refine Finset.disjoint_left.mpr ?_
  rintro (a | l) ha hb
  · exact Finset.disjoint_left.mp hd (mem_toLeft.mpr ha) (mem_toLeft.mpr hb)
  · obtain ⟨⟨a, ha'⟩, hle⟩ := hC l (mem_toRight.mpr ha)
    exact Finset.disjoint_left.mp hd (hle ha') ((hB l (mem_toRight.mpr hb)).2 ha')

private theorem mass_factors {inc : Λ → Finset A} {D : Finset (A ⊕ Λ)}
    {π : Finset (Finset (A ⊕ Λ))} (hπ : π ∈ locPartitions D)
    (hinc : ∀ C ∈ π, hasIncidences inc C) (val : Λ → ℝ) (test : A → Finset Λ → ℝ) :
    componentMass inc val test D = ∏ C ∈ π, componentMass inc val test C := by
  obtain ⟨_, hd, hu⟩ := mem_partitions.mp hπ
  let w (D : Finset (A ⊕ Λ)) (v : A ⊕ Λ) :=
    match v with
    | .inl a => test a (D.toRight.filter fun l => a ∈ inc l)
    | .inr l => val l
  change (∏ v ∈ D, w D v) = ∏ C ∈ π, ∏ v ∈ C, w C v
  have hprod : (∏ x ∈ D, w D x) = ∏ C ∈ π, ∏ x ∈ C, w D x := by
    simpa only [hu, id_eq] using Finset.prod_biUnion (f := w D) hd
  rw [hprod]
  refine prod_congr rfl (fun C hC => prod_congr rfl fun v hv => ?_)
  cases v with
  | inr l => rfl
  | inl a =>
    change test a _ = test a _
    congr 1
    ext l
    simp only [mem_filter, mem_toRight]
    refine ⟨?_, fun h => ⟨part_subset hπ hC h.1, h.2⟩⟩
    rintro ⟨hl, ha⟩
    rw [← hu] at hl
    obtain ⟨B, hB, hlB⟩ := mem_biUnion.mp hl
    have haB := mem_toLeft.mp ((hinc B hB l (mem_toRight.mpr hlB)).2 ha)
    have hBC : B = C := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd hB hC hn) haB hv
    exact ⟨hBC ▸ hlB, ha⟩

private theorem regionPartition {inc : Λ → Finset A} {D : Finset (A ⊕ Λ)}
    {π : Finset (Finset (A ⊕ Λ))} (hπ : π ∈ locPartitions D)
    (hi : ∀ C ∈ π, hasIncidences inc C) :
    π.image Finset.toLeft ∈ locPartitions D.toLeft := by
  obtain ⟨hne, hd, hu⟩ := mem_partitions.mp hπ
  refine mem_partitions.mpr ⟨?_, ?_, ?_⟩
  · rintro U hU
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hU
    exact incidences_nonempty_left (hi C hC) (hne C hC)
  · intro U hU W hW hn
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hU
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hW
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp (hd hC hB (fun h => hn (congrArg Finset.toLeft h)))
        (mem_toLeft.mp hx) (mem_toLeft.mp hy)
  · ext a
    rw [← hu]
    simp only [mem_biUnion, mem_image, mem_toLeft, id_eq]
    exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, ha⟩ => ⟨C, hC, mem_toLeft.mp ha⟩,
      fun ⟨C, hC, ha⟩ => ⟨C.toLeft, ⟨C, hC, rfl⟩, mem_toLeft.mpr ha⟩⟩

private def lifts (inc : Λ → Finset A) (U : Finset A) : Finset (Finset (A ⊕ Λ)) :=
  univ.filter (fun C => C.toLeft = U ∧ hasIncidences inc C)

private def liftParts (π : Finset (Finset A))
    (f : (U : Finset A) → U ∈ π → Finset (A ⊕ Λ)) : Finset (Finset (A ⊕ Λ)) :=
  π.attach.image (fun U => f U.val U.property)

omit [Fintype A] [Fintype Λ] in
private theorem mem_liftParts {π : Finset (Finset A)}
    {f : (U : Finset A) → U ∈ π → Finset (A ⊕ Λ)} {C : Finset (A ⊕ Λ)} :
    C ∈ liftParts π f ↔ ∃ U, ∃ hU : U ∈ π, f U hU = C := by
  simp [liftParts, Subtype.exists]

private theorem lift_data {inc : Λ → Finset A} {π : Finset (Finset A)}
    {f : (U : Finset A) → U ∈ π → Finset (A ⊕ Λ)}
    (hf : f ∈ π.pi (lifts inc)) (U : Finset A) (hU : U ∈ π) :
    (f U hU).toLeft = U ∧ hasIncidences inc (f U hU) :=
  (mem_filter.mp (mem_pi.mp hf U hU)).2

private theorem lift_image {inc : Λ → Finset A} {π : Finset (Finset A)}
    {f : (U : Finset A) → U ∈ π → Finset (A ⊕ Λ)} (hf : f ∈ π.pi (lifts inc)) :
    (liftParts π f).image Finset.toLeft = π := by
  ext U
  simp only [mem_image, mem_liftParts]
  constructor
  · rintro ⟨C, ⟨W, hW, rfl⟩, h⟩
    exact ((lift_data hf W hW).1.symm.trans h) ▸ hW
  · intro hU
    exact ⟨f U hU, ⟨U, hU, rfl⟩, (lift_data hf U hU).1⟩

private theorem lift_partition {inc : Λ → Finset A} {S : Finset A} {π : Finset (Finset A)}
    (hπ : π ∈ locPartitions S) {f : (U : Finset A) → U ∈ π → Finset (A ⊕ Λ)}
    (hf : f ∈ π.pi (lifts inc)) :
    let τ := liftParts π f
    let D := τ.biUnion id
    D.toLeft = S ∧ hasIncidences inc D ∧ τ ∈ locPartitions D ∧
      ∀ C ∈ τ, hasIncidences inc C := by
  dsimp only
  obtain ⟨hne, hd, hu⟩ := mem_partitions.mp hπ
  have hi : ∀ C ∈ liftParts π f, hasIncidences inc C := by
    intro C hC
    obtain ⟨U, hU, rfl⟩ := mem_liftParts.mp hC
    exact (lift_data hf U hU).2
  refine ⟨?_, ?_, ?_, hi⟩
  · ext a
    rw [← hu]
    simp only [mem_toLeft, mem_biUnion, id_eq, mem_liftParts]
    constructor
    · rintro ⟨C, ⟨U, hU, rfl⟩, ha⟩
      exact ⟨U, hU, (lift_data hf U hU).1 ▸ mem_toLeft.mpr ha⟩
    · rintro ⟨U, hU, ha⟩
      exact ⟨f U hU, ⟨U, hU, rfl⟩, mem_toLeft.mp ((lift_data hf U hU).1.symm ▸ ha)⟩
  · intro l hl
    obtain ⟨C, hC, hlC⟩ := mem_biUnion.mp (mem_toRight.mp hl)
    obtain ⟨hn, hs⟩ := hi C hC l (mem_toRight.mpr hlC)
    exact ⟨hn, fun a ha => mem_toLeft.mpr
      (mem_biUnion.mpr ⟨C, hC, mem_toLeft.mp (hs ha)⟩)⟩
  · apply mem_partitions.mpr
    refine ⟨?_, ?_, Eq.refl _⟩
    · intro C hC
      obtain ⟨U, hU, rfl⟩ := mem_liftParts.mp hC
      obtain ⟨a, ha⟩ := hne U hU
      exact ⟨Sum.inl a, mem_toLeft.mp ((lift_data hf U hU).1.symm ▸ ha)⟩
    · intro C hC B hB hn
      obtain ⟨U, hU, rfl⟩ := mem_liftParts.mp hC
      obtain ⟨W, hW, rfl⟩ := mem_liftParts.mp hB
      refine eq_of_common_incidence (lift_data hf U hU).2 (lift_data hf W hW).2 ?_
      change Disjoint (f U hU).toLeft (f W hW).toLeft
      rw [(lift_data hf U hU).1, (lift_data hf W hW).1]
      exact hd hU hW (fun h => hn (by subst W; rfl))

private theorem sum_region_lifts (inc : Λ → Finset A) (S : Finset A)
    (w : Finset (A ⊕ Λ) → ℝ) :
    (∑ D ∈ univ.filter (fun D : Finset (A ⊕ Λ) => D.toLeft = S ∧ hasIncidences inc D),
      ∑ τ ∈ (locPartitions D).filter (fun τ => ∀ C ∈ τ, hasIncidences inc C), ∏ C ∈ τ, w C) =
      ∑ π ∈ locPartitions S, ∏ U ∈ π, ∑ C ∈ lifts inc U, w C := by
  classical
  simp_rw [prod_sum]
  rw [sum_sigma', sum_sigma']
  symm
  let embed (p : Σ π : Finset (Finset A), (U : Finset A) → U ∈ π → Finset (A ⊕ Λ)) :
      Finset (A ⊕ Λ) × Finset (Finset (A ⊕ Λ)) :=
    ⟨(liftParts p.1 p.2).biUnion id, liftParts p.1 p.2⟩
  refine sum_nbij (fun p => (⟨(embed p).1, (embed p).2⟩ :
    Σ _ : Finset (A ⊕ Λ), Finset (Finset (A ⊕ Λ)))) ?_ ?_ ?_ ?_
  · rintro ⟨π, f⟩ hp
    obtain ⟨hπ, hf⟩ := mem_sigma.mp hp
    obtain ⟨hS, hd, hτ, hi⟩ := lift_partition hπ hf
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hS, hd⟩, mem_filter.mpr ⟨hτ, hi⟩⟩
  · rintro ⟨π, f⟩ hp ⟨π', f'⟩ hp' he
    have hf := (mem_sigma.mp hp).2
    have hf' := (mem_sigma.mp hp').2
    have hτ : liftParts π f = liftParts π' f' :=
      congrArg (fun p : Σ _ : Finset (A ⊕ Λ), Finset (Finset (A ⊕ Λ)) => p.2) he
    have hπ := (lift_image hf).symm.trans
      ((congrArg (image Finset.toLeft) hτ).trans (lift_image hf'))
    subst π'
    congr 1
    funext U hU
    have hm : f U hU ∈ liftParts π f' := hτ ▸ mem_liftParts.mpr ⟨U, hU, rfl⟩
    obtain ⟨W, hW, he⟩ := mem_liftParts.mp hm
    have hWU := (lift_data hf' W hW).1.symm.trans
      ((congrArg Finset.toLeft he).trans (lift_data hf U hU).1)
    subst W
    exact he.symm
  · rintro ⟨D, τ⟩ hp
    obtain ⟨hD, hτ⟩ := mem_sigma.mp hp
    obtain ⟨_, hS, _⟩ := mem_filter.mp hD
    obtain ⟨hτ, hi⟩ := mem_filter.mp hτ
    let π := τ.image Finset.toLeft
    have hπ : π ∈ locPartitions S := hS ▸ regionPartition hτ hi
    have hpick (U : Finset A) (hU : U ∈ π) := mem_image.mp hU
    let f (U : Finset A) (hU : U ∈ π) := (hpick U hU).choose
    have hf (U : Finset A) (hU : U ∈ π) :
        f U hU ∈ τ ∧ (f U hU).toLeft = U := (hpick U hU).choose_spec
    refine ⟨⟨π, f⟩, mem_sigma.mpr ⟨hπ, mem_pi.mpr fun U hU =>
      mem_filter.mpr ⟨mem_univ _, (hf U hU).2, hi _ (hf U hU).1⟩⟩, ?_⟩
    have hτ' : liftParts π f = τ := by
      ext C
      rw [mem_liftParts]
      refine ⟨fun ⟨U, hU, he⟩ => he ▸ (hf U hU).1, fun hC => ?_⟩
      have hU : C.toLeft ∈ π := mem_image_of_mem _ hC
      refine ⟨C.toLeft, hU, ?_⟩
      by_contra hn
      have hd := (mem_partitions.mp hτ).2.1 (hf C.toLeft hU).1 hC hn
      obtain ⟨a, ha⟩ := incidences_nonempty_left (hi C hC) ((mem_partitions.mp hτ).1 C hC)
      exact Finset.disjoint_left.mp hd (mem_toLeft.mp ((hf C.toLeft hU).2.symm ▸ ha))
        (mem_toLeft.mp ha)
    have hu : τ.biUnion id = D := (mem_partitions.mp hτ).2.2
    simp only [embed, hτ', hu]
  · rintro ⟨π, f⟩ hp
    have hf := (mem_sigma.mp hp).2
    change (∏ U ∈ π.attach, w (f U.val U.property)) = ∏ C ∈ liftParts π f, w C
    rw [liftParts, prod_image]
    intro U _ W _ h
    exact Subtype.ext ((lift_data hf U.val U.property).1.symm.trans
      ((congrArg Finset.toLeft h).trans (lift_data hf W.val W.property).1))

theorem component_expansion (inc : Λ → Finset A) (clash : Λ → Λ → Prop)
    (hsym : ∀ l k, clash l k ↔ clash k l)
    (val : Λ → ℝ) (test : A → Finset Λ → ℝ) (S : Finset A) :
    (∑ D ∈ univ.filter (fun D : Finset (A ⊕ Λ) =>
      D.toLeft = S ∧ hasIncidences inc D ∧ separatedLabels clash D),
        componentMass inc val test D) =
      locPartitionSum (fun U => ∑ D ∈ univ.filter (fun D : Finset (A ⊕ Λ) => D.toLeft = U),
        componentCoeff inc clash val test D) S := by
  let w (D : Finset (A ⊕ Λ)) := componentCoeff inc clash val test D
  change _ = ∑ π ∈ locPartitions S, ∏ U ∈ π,
    ∑ D ∈ univ.filter (fun D : Finset (A ⊕ Λ) => D.toLeft = U), w D
  have hsum (U : Finset A) :
      (∑ D ∈ univ.filter (fun D : Finset (A ⊕ Λ) => D.toLeft = U), w D) =
        ∑ D ∈ lifts inc U, w D := by
    rw [show lifts inc U = (univ.filter (fun D : Finset (A ⊕ Λ) =>
      D.toLeft = U)).filter (hasIncidences inc) by ext D; simp [lifts]]
    symm
    rw [sum_filter]
    exact sum_congr rfl fun D _ => by by_cases h : hasIncidences inc D <;>
      simp [w, componentCoeff, h]
  simp_rw [hsum]
  rw [← sum_region_lifts inc S w]
  rw [show (univ.filter (fun D : Finset (A ⊕ Λ) =>
      D.toLeft = S ∧ hasIncidences inc D ∧ separatedLabels clash D)) =
      (univ.filter (fun D : Finset (A ⊕ Λ) =>
        D.toLeft = S ∧ hasIncidences inc D)).filter (separatedLabels clash)
    by ext D; simp [and_assoc]]
  rw [sum_filter (s := univ.filter (fun D : Finset (A ⊕ Λ) =>
    D.toLeft = S ∧ hasIncidences inc D))]
  refine sum_congr rfl fun D hD => ?_

  obtain ⟨_, _, hinc⟩ := mem_filter.mp hD
  have htest : (if separatedLabels clash D then componentMass inc val test D else 0) =
      (if separatedLabels clash D then (1 : ℝ) else 0) * componentMass inc val test D := by
    split <;> simp
  rw [htest, sum_hardCore inc clash hsym D hinc, sum_mul]
  refine sum_congr rfl fun τ hτ => ?_
  obtain ⟨hτ, hi⟩ := mem_filter.mp hτ
  rw [mass_factors hτ hi, ← prod_mul_distrib]
  exact prod_congr rfl fun C hC => by
    simp [w, componentCoeff, (mem_partitions.mp hτ).1 C hC, hi C hC]

end SigmaModel.LocPartitionProof



