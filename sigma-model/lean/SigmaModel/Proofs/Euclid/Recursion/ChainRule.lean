module

public import SigmaModel.Proofs.Euclid.Recursion.ChainCalculus
public import SigmaModel.Proofs.Euclid.Recursion.DecorationLists

/-!
# Labelled root chain rule
P2:L2625–2633. Expand the ordinary Fréchet chain rule into scalar
coordinate components, retaining direct labels and all moving blocks.
-/

public section

open Finset
open scoped Topology

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {ι κ L : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [DecidableEq L] {d n : ℕ}

abbrev ValidDecoration (n : ℕ) (I : Type) :=
  {a : Σ c : OrderedFinpartition n, Fin c.length → Option I //
    ∀ i, a.2 i = none → a.1.partSize i = 1}

@[expose] def rootTerm (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (P : (κ → ℝ) → EuclidCoords ι d) (θ : κ → ℝ) (k : κ)
    (label : L → κ) {J : Finset L} (a : DecoratedData J (EuclidCoord ι d)) : ℝ :=
  euclidJet W (k :: a.1.1.toList.map label) (a.2.1.parts.attach.toList.map a.2.2) θ (P θ) *
    ∏ B : a.2.1.parts, euclidParamPartial (fun u => P u (a.2.2 B))
      (B.1.toList.map label) θ

variable (e : Fin n ↪ L) (label : L → κ)
variable (P : (κ → ℝ) → EuclidCoords ι d) (θ : κ → ℝ)

@[expose] def blockCoeff (c : OrderedFinpartition n) (i : Fin c.length)
    (o : Option (EuclidCoord ι d)) : ℝ :=
  match o with
  | none => if c.partSize i = 1 then 1 else 0
  | some a => euclidParamPartial (fun u => P u a)
      (List.ofFn (fun j => label (e (c.emb i j)))) θ

omit [DecidableEq ι] in
private theorem coeff_product (hP : ContDiffAt ℝ (⊤ : ℕ∞) P θ)
    (c : OrderedFinpartition n) (w : Fin c.length → Option (EuclidCoord ι d))
    (hv : ∀ i, w i = none → c.partSize i = 1) :
    ∏ i, blockCoeff e label P θ c i (w i) =
      ∏ B : (movingPartition e c w).parts,
        euclidParamPartial (fun u => P u (movingComponent e c w B))
          (B.1.toList.map label) θ := by
  classical
  rw [← prod_subset (subset_univ (movingIndices c w))
    (f := fun i => blockCoeff e label P θ c i (w i)) (by
      intro i _ hi
      have hn : w i = none := by simpa [movingIndices] using hi
      simp [blockCoeff, hn,hv i hn])]
  rw [← prod_attach]
  refine Fintype.prod_equiv (movingEquiv e c w) _ _ fun i => ?_
  rw [movingComponent_eq e c w i, blockCoeff]
  -- The same component occurs on both sides; only the enumeration of its block differs.
  apply partial_perm (contDiffAt_pi.mp hP _)
  have h := (block_list_perm e c i.1).map label
  change (List.ofFn (fun j => label (e (c.emb i.1 j)))).Perm
    ((mappedBlock e c i.1).toList.map label)
  simpa only [List.map_ofFn, Function.comp_def] using h

variable {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}

private theorem ordered_term (hW : EuclidParamTest U W) (hθ : θ ∈ U)
    (hP : ContDiffAt ℝ (⊤ : ℕ∞) P θ) (k : κ) (c : OrderedFinpartition n)
    (w : Fin c.length → Option (EuclidCoord ι d)) :
    (∏ i, blockCoeff e label P θ c i (w i)) *
      iteratedFDeriv ℝ c.length (Function.uncurry (euclidJet W [k] [])) (θ,P θ)
        (jetDirection ∘ incidentWord e c w label) =
    if ∀ i, w i = none → c.partSize i = 1 then
      rootTerm W P θ k label (decorationData e c w) else 0 := by
  classical
  split_ifs with hv
  · rw [outer_jet hW hθ, coeff_product e label P θ hP c w hv, rootTerm]
    rw [mul_comm]
    congr 1
    have hperm := (incident_word_perm e c w label hv).append_right [Sum.inl k]
    have hperm' := hperm.trans (List.perm_append_comm)
    apply mixed_perm hW hθ
    change (List.ofFn (incidentWord e c w label) ++ [Sum.inl k]).Perm
      ((k :: (directSet e c w).toList.map label).map Sum.inl ++
        ((movingPartition e c w).parts.attach.toList.map (movingComponent e c w)).map Sum.inr)
    simpa only [List.map_cons, List.singleton_append, List.map_map, Function.comp_def,
      List.cons_append, List.nil_append] using hperm'
  · push Not at hv
    obtain ⟨i,hi,hni⟩ := hv
    have hz : blockCoeff e label P θ c i (w i) = 0 := by simp [blockCoeff,hi,hni]
    rw [prod_eq_zero (mem_univ i) hz, zero_mul]

/-- Chain rule before reindexing the ordered partitions by their direct
parameter labels and their moving coordinate blocks. -/
private theorem ordered_chain (hW : EuclidParamTest U W) (hθ : θ ∈ U)
    (hP : ContDiffAt ℝ (⊤ : ℕ∞) P θ) (k : κ) :
    euclidParamPartial (fun u => euclidJet W [k] [] u (P u))
      (List.ofFn (label ∘ e)) θ =
    ∑ c : OrderedFinpartition n, ∑ w : Fin c.length → Option (EuclidCoord ι d),
      if ∀ i, w i = none → c.partSize i = 1 then
        rootTerm W P θ k label (decorationData e c w) else 0 := by
  classical
  let F := Function.uncurry (euclidJet W [k] [])
  let T := fun u => (u,P u)
  have hF : ContDiffAt ℝ (⊤ : ℕ∞) F (T θ) :=
    (mixed_smooth hW.1 hW.2.1 [Sum.inl k]).contDiffAt
      ((hW.1.prod isOpen_univ).mem_nhds ⟨hθ,Set.mem_univ _⟩)
  have hT : ContDiffAt ℝ (⊤ : ℕ∞) T θ := contDiffAt_id.prodMk hP
  change euclidParamPartial (F ∘ T) (List.ofFn (label ∘ e)) θ = _
  rw [partial_ofFn (label ∘ e) (hF.comp θ hT)]
  change iteratedFDeriv ℝ n (F ∘ T) θ (fun i => Pi.single (label (e i)) 1) = _
  rw [iteratedFDeriv_comp hF hT (by simp)]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, Function.comp_def]
  apply sum_congr rfl
  intro c _
  have h (i : Fin c.length) :=
    path_derivative_coordinates hP (c.partSize_pos i) (fun j => label (e (c.emb i j)))
  dsimp only [T]
  simp_rw [h]
  rw [ContinuousMultilinearMap.map_sum]
  apply sum_congr rfl
  intro w _
  have hvec : (fun i => match w i with
      | none => (if c.partSize i = 1 then (1 : ℝ) else 0) •
          jetDirection (Sum.inl (label (e (c.emb i ⟨0,c.partSize_pos i⟩))))
      | some a => euclidParamPartial (fun u => P u a)
          (List.ofFn (fun j => label (e (c.emb i j)))) θ • jetDirection (Sum.inr a)) =
      fun i => blockCoeff e label P θ c i (w i) •
        jetDirection (incidentWord e c w label i) := by
    funext i
    cases hi : w i <;> simp [hi,blockCoeff,incidentWord,firstLabel]
  calc
    _ = iteratedFDeriv ℝ c.length F (θ,P θ)
        (fun i => blockCoeff e label P θ c i (w i) •
          jetDirection (incidentWord e c w label i)) :=
      congrArg (fun v => iteratedFDeriv ℝ c.length F (θ,P θ) v) hvec
    _ = _ := by
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
      exact ordered_term e label P θ hW hθ hP k c w

theorem root_chain (hW : EuclidParamTest U W) (hθ : θ ∈ U)
    (hP : ContDiffAt ℝ (⊤ : ℕ∞) P θ) (k : κ) :
    euclidParamPartial (fun u => euclidJet W [k] [] u (P u))
      (List.ofFn (label ∘ e)) θ =
    ∑ a : ValidDecoration n (EuclidCoord ι d),
      rootTerm W P θ k label (decorationData e a.1.1 a.1.2) := by
  classical
  rw [ordered_chain e label P θ hW hθ hP k]
  calc
    _ = ∑ a : Σ c : OrderedFinpartition n, Fin c.length → Option (EuclidCoord ι d),
        if ∀ i, a.2 i = none → a.1.partSize i = 1 then
          rootTerm W P θ k label (decorationData e a.1 a.2) else 0 := by
      rw [Fintype.sum_sigma]
    _ = _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _
        (fun a => mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ a,h⟩⟩) _

@[expose] def bareDecoration (n : ℕ) (I : Type) : ValidDecoration n I :=
  ⟨⟨OrderedFinpartition.atomic n, fun _ => none⟩, fun _ _ => rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- When there are no moving blocks, every block is a direct singleton. -/
theorem bare_unique (a : ValidDecoration n (EuclidCoord ι d))
    (h : (decorationData e a.1.1 a.1.2).2.1.parts = ∅) :
    a = bareDecoration n (EuclidCoord ι d) := by
  classical
  rcases a with ⟨⟨c,w⟩,hv⟩
  change (movingPartition e c w).parts = ∅ at h
  have hw : w = fun _ => none := by
    funext i
    by_contra hn
    have hi : i ∈ movingIndices c w := mem_filter.mpr ⟨mem_univ _,hn⟩
    have hmem : mappedBlock e c i ∈ (movingPartition e c w).parts :=
      mem_image_of_mem _ hi
    rw [h] at hmem
    exact notMem_empty _ hmem
  have hD : directSet e c w = univ.map e := by
    apply eq_of_subset_of_card_le (direct_subset e c w)
    have hs := (movingPartition e c w).sup_parts
    rw [h, sup_empty, bot_eq_empty] at hs
    exact card_le_card (sdiff_eq_empty_iff_subset.mp hs.symm)
  have hc : c = OrderedFinpartition.atomic n := by
    apply orderedParts_injective
    have hfull := allBlocks_eq e c w hv
    rw [h, union_empty, hD] at hfull
    apply Finset.image_injective (Finset.map_injective e)
    rw [image_image, image_image]
    change univ.image (mappedBlock e c) = univ.image (mappedBlock e (OrderedFinpartition.atomic n))
    rw [hfull]
    ext B
    simp only [mem_image, mem_univ, true_and, mem_map]
    have hsingle (i : Fin n) : mappedBlock e (OrderedFinpartition.atomic n) i = {e i} := by
      simpa [firstLabel] using mappedBlock_single e (OrderedFinpartition.atomic n) i rfl
    constructor
    · rintro ⟨j,⟨i,rfl⟩,rfl⟩
      exact ⟨i,hsingle i⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e i,⟨i,rfl⟩,(hsingle i).symm⟩
  subst c
  subst w
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem bare_parts :
    (decorationData e (bareDecoration n (EuclidCoord ι d)).1.1
      (bareDecoration n (EuclidCoord ι d)).1.2).2.1.parts = ∅ := by
  simp [decorationData,bareDecoration,movingPartition,movingIndices]

theorem bare_term (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (k : κ) :
    rootTerm W P θ k label
      (decorationData e (bareDecoration n (EuclidCoord ι d)).1.1
        (bareDecoration n (EuclidCoord ι d)).1.2) =
      euclidJet W (k :: (univ.map e).toList.map label) [] θ (P θ) := by
  have hD : directSet e (OrderedFinpartition.atomic n)
      (fun _ : Fin (OrderedFinpartition.atomic n).length => (none : Option (EuclidCoord ι d))) =
      univ.map e := by
    apply subset_antisymm (direct_subset _ _ _)
    intro j hj
    obtain ⟨i,hi⟩ := mappedBlock_cover e (OrderedFinpartition.atomic n) hj
    exact mem_biUnion.mpr ⟨i,by simp [directIndices],hi⟩
  let a := decorationData e (bareDecoration n (EuclidCoord ι d)).1.1
    (bareDecoration n (EuclidCoord ι d)).1.2
  have hp : a.2.1.parts = ∅ := bare_parts (ι := ι) (d := d) e
  let : IsEmpty a.2.1.parts := ⟨fun ⟨B,hB⟩ => by
    rw [hp] at hB
    exact notMem_empty _ hB⟩
  have hl : a.2.1.parts.attach.toList.map a.2.2 = [] := by
    apply List.length_eq_zero_iff.mp
    simp [hp]
  change rootTerm W P θ k label a = _
  rw [rootTerm, hl, Fintype.prod_empty, mul_one]
  change euclidJet W (k :: (directSet e (OrderedFinpartition.atomic n)
    (fun _ => (none : Option (EuclidCoord ι d)))).toList.map label) [] θ (P θ) = _
  rw [hD]

end

end SigmaModel.EuclidRecursion
