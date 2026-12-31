module

public import SigmaModel.Proofs.Exp.Translation.LocalFactors

/-! Retained paths and old terms in WeightTranslation (L1463–L1468, L1752). -/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

theorem pathSites_shift (a x z : Lattice) :
    pathSites (x + a) (z + a) = (pathSites x z).image (siteShift a) := by
  classical
  ext y
  obtain ⟨y, rfl⟩ := (Equiv.addRight a).surjective y
  change y + a ∈ _ ↔ y + a ∈ _
  rw [mem_siteShift_image]
  simp only [pathSites, Finset.mem_filter, Finset.mem_Icc, Pi.le_def, Pi.add_apply,
    Pi.inf_apply, Pi.sup_apply, min_add_add_right, max_add_add_right,
    add_le_add_iff_right, add_right_cancel_iff]

theorem bondPathSites_shift (a : Lattice) (e f : EdgeOf Lattice) :
    bondPathSites (edgeShift a e) (edgeShift a f) =
      (bondPathSites e f).image (siteShift a) := by
  simp only [bondPathSites, Finset.image_union, add_right_comm _ a,
    pathSites_shift]

theorem pathBonds_shift (a o r : Site 0 0) :
    pathBonds (o + a) r = (pathBonds o r).image (fun e => (e.1 + a, e.2)) := by
  classical
  simp only [pathBonds, Finset.image_union, Finset.image_image, Function.comp_def,
    add_right_comm o a]

theorem polyGraphOn_shift (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (r : Fin k → Site 0 0 × Site 0 0) (o a : Site 0 0) :
    polyGraphOn sym r (o + a) =
      (polyGraphOn sym r o).image (fun e => (e.1 + a, e.2)) := by
  simp only [polyGraphOn, pathBonds_shift, Finset.image_union]
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨g,hg,i,hi⟩ | ⟨i,hi⟩)
    · rcases hi with ⟨e,he,hx⟩ | ⟨e,he,hx⟩
      · exact Or.inl ⟨e, ⟨g,hg,i,Or.inl he⟩, hx⟩
      · exact Or.inl ⟨e, ⟨g,hg,i,Or.inr he⟩, hx⟩
    · rcases hi with ⟨e,he,hx⟩ | ⟨e,he,hx⟩
      · exact Or.inr ⟨e, ⟨i,Or.inl he⟩, hx⟩
      · exact Or.inr ⟨e, ⟨i,Or.inr he⟩, hx⟩
  · rintro (⟨e,⟨g,hg,i,hi⟩,hx⟩ | ⟨e,⟨i,hi⟩,hx⟩)
    · rcases hi with he | he
      · exact Or.inl ⟨g,hg,i,Or.inl ⟨e,he,hx⟩⟩
      · exact Or.inl ⟨g,hg,i,Or.inr ⟨e,he,hx⟩⟩
    · rcases hi with he | he
      · exact Or.inr ⟨i,Or.inl ⟨e,he,hx⟩⟩
      · exact Or.inr ⟨i,Or.inr ⟨e,he,hx⟩⟩

theorem polyTermOn_shift {n k : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin k → Site 0 0 × Site 0 0) (o a : Site 0 0) (q : Config (Site 0 0) n) :
    polyTermOn sym r (o + a) (fun x => q (x - a)) = polyTermOn sym r o q := by
  simp only [polyTermOn, tangAt, unitSquare, add_sub_cancel_right,
    show ∀ z : Site 0 0, o + a + z - a = o + z from fun z => by abel,
    show ∀ z : Site 0 0, o + a - z - a = o - z from fun z => by abel]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K
variable (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
local notation "s'" => shiftState D.g a s
local notation "d" => D.g.mat *ᵥ a

private theorem planeLift (x : Lattice) : Periods.plane.lift x = x := rfl

private theorem planeImage (P : Finset Lattice) [DecidableEq Lattice] :
    P.image Periods.plane.proj = P := by
  ext x
  simp only [Finset.mem_image]
  change (∃ y ∈ P, y = x) ↔ x ∈ P
  simp

private theorem planeProjEdge (e : EdgeOf Lattice) : Periods.plane.projEdge e = e := rfl

include h

theorem tailInSummand_shift (P : Finset Lattice) (e : EdgeOf Lattice)
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    (X).tailInSummand s' (P.image (siteShift a)) (edgeShift d e)
      (edgeShift d f.1, edgeShift d f.2) = (X).tailInSummand s P e f := by
  obtain ⟨ε, hε⟩ := h.root
  simp only [StepOn.tailInSummand, planeLift, planeImage, planeProjEdge, edgeShift, Prod.eta,
    bondPathSites_shift, ← Finset.image_union, blocksOf_shift h.grid,
    (Finset.image_injective (siteShift_injective a)).eq_iff,
    edgePlace_shift, planePlaceDist_shift, hε, edgeKer, add_sub_add_right_eq_sub,
    shiftState, diff_shift s.q d]

theorem tailOutSummand_shift (P : Finset Lattice) (e : EdgeOf Lattice)
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    (X).tailOutSummand s' (P.image (siteShift a)) (edgeShift a e)
      (edgeShift a f.1, edgeShift a f.2) = (X).tailOutSummand s P e f := by
  obtain ⟨ε, hε⟩ := h.root'
  simp only [StepOn.tailOutSummand, planeLift, planeImage, planeProjEdge, edgeShift, Prod.eta,
    bondPathSites_shift, ← Finset.image_union,
    (Finset.image_injective (siteShift_injective a)).eq_iff,
    coarsePlace_shift, planePlaceDist_shift, hε, edgeKer, add_sub_add_right_eq_sub,
    shiftState, diff_shift s.V a]

omit h

theorem hasOutput_shift : hasOutput (s').m ↔ hasOutput s.m := by
  unfold hasOutput
  change (∃ f, Sum.inr (Sum.inr f) ∈ s.m.image (markEquiv D.g a)) ↔ _
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, rfl⟩ := (edgeEquiv a).surjective f
    exact ⟨e, (mem_image_equiv (markEquiv D.g a) s.m (.inr (.inr e))).1 hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨edgeShift a f, Finset.mem_image_of_mem (markEquiv D.g a) hf⟩

include h

theorem tailIn_shift (o : Lattice) (P : Finset Lattice) :
    (X).tailIn s' (o + a) (P.image (siteShift a)) = (X).tailIn s o P := by
  unfold StepOn.tailIn
  rw [show (X).edges (s').B = ((X).edges s.B).image (edgeShift d) from edges_shift a s.B,
    Finset.sum_image (fun _ _ _ _ he => edgeShift_injective d he)]
  apply Finset.sum_congr rfl
  intro e _
  have ht : (∑' f, (X).tailInSummand s' (P.image (siteShift a)) (edgeShift d e) f) =
      ∑' f, (X).tailInSummand s P e f := by
    rw [← (Equiv.prodCongr (edgeEquiv d) (edgeEquiv d)).tsum_eq]
    exact tsum_congr fun f => tailInSummand_shift (F := F) (K := K) h a s P e f
  have hm : Periods.plane.mask D.S.rStar D.u (s').q (edgeShift d e) =
      Periods.plane.mask D.S.rStar D.u s.q e := mask_shift d s.q e D.S.rStar D.u
  rw [ht, hm, endWeight_shift h a]

theorem tailOut_shift (o : Lattice) (P : Finset Lattice) :
    (X).tailOut s' (o + a) (P.image (siteShift a)) = (X).tailOut s o P := by
  unfold StepOn.tailOut
  rw [show (s').B = s.B.image (siteShift a) from rfl,
    bondsIn_shift,
    Finset.sum_image (fun _ _ _ _ he => edgeShift_injective a he)]
  apply Finset.sum_congr rfl
  intro e _
  have ht : (∑' f, (X).tailOutSummand s' (P.image (siteShift a)) (edgeShift a e) f) =
      ∑' f, (X).tailOutSummand s P e f := by
    rw [← (Equiv.prodCongr (edgeEquiv a) (edgeEquiv a)).tsum_eq]
    exact tsum_congr fun f => tailOutSummand_shift (F := F) (K := K) h a s P e f
  have hm : Periods.plane.mask D.S.rStar D.u' (s').V (edgeShift a e) =
      Periods.plane.mask D.S.rStar D.u' s.V e := mask_shift a s.V e D.S.rStar D.u'
  rw [ht, hm, coarseEndWeight_shift a]
  exact congrArg (fun z => coarseEndWeight Periods.plane e o * (z / 2) *
    ∑' f, (X).tailOutSummand s P e f)
    (if_congr (hasOutput_shift a s) rfl rfl)

omit h

theorem graphMask_shift (E : Finset (EdgeOf Lattice)) :
    (X).graphMask s' (E.image (edgeShift d)) = (X).graphMask s E := by
  classical
  have hn (e : EdgeOf Lattice) :
      (X).Near (s').m 14 (Periods.plane.bondPlace (edgeShift d e)) ↔
        (X).Near s.m 14 (Periods.plane.bondPlace e) := by
    change IsNear D.g Periods.plane Periods.plane (s.m.image (markEquiv D.g a)) _
      (edgePlace (edgeShift d e)) ↔ IsNear D.g Periods.plane Periods.plane s.m _ (edgePlace e)
    rw [edgePlace_shift, near_shift]
  have hnear :
      (∀ e ∈ E.image (edgeShift d), ¬ (X).Near (s').m 14 (Periods.plane.bondPlace e)) ↔
        ∀ e ∈ E, ¬ (X).Near s.m 14 (Periods.plane.bondPlace e) := by
    constructor
    · intro hh e he
      exact fun he' => hh _ (Finset.mem_image_of_mem _ he) ((hn e).2 he')
    · intro hh e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      exact fun he' => hh f hf ((hn f).1 he')
  have hs : Periods.plane.Short D.u (E.image (edgeShift d)) (s').q ↔
      Periods.plane.Short D.u E s.q := by
    unfold Periods.Short
    constructor
    · intro hh e he
      simpa only [shiftState, diff_shift] using hh _ (Finset.mem_image_of_mem _ he)
    · intro hh e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      simpa only [shiftState, diff_shift] using hh f hf
  unfold StepOn.graphMask
  rw [Finset.prod_image (fun _ _ _ _ he => edgeShift_injective d he)]
  apply if_congr hnear
  · simp only [shiftState, diff_shift]
  · exact if_congr hs rfl rfl

private theorem toPlane_add (x y : Lattice) : toPlane (x + y) = toPlane x + toPlane y := by
  apply Prod.ext <;> rfl

theorem polyEdges_shift {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice) :
    (X).polyEdges r (x + d) = ((X).polyEdges r x).image (edgeShift d) := by
  simp only [StepOn.polyEdges, Periods.plane, id_eq, toPlane_add, polyGraphOn_shift,
    Finset.image_image, Function.comp_def, LocSiteSums.toLattice_add,
    LocSiteSums.toLattice_toPlane, Periods.projEdge, AddMonoidHom.id_apply, edgeShift]
  ext e
  simp only [Finset.mem_image]

include h

omit h

private theorem polyValue_shift {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (x : Lattice) :
    polyTermOn D.sym r (toPlane (x + d)) (Periods.plane.extend (s').q) =
      polyTermOn D.sym r (toPlane x) (Periods.plane.extend s.q) := by
  have he : Periods.plane.extend (s').q =
      fun y => Periods.plane.extend s.q (y - toPlane d) := by
    funext y
    simp only [Periods.extend, Periods.plane, AddMonoidHom.id_apply, shiftState]
    have hh := LocSiteSums.toLattice_add (y - toPlane d) (toPlane d)
    rw [sub_add_cancel, LocSiteSums.toLattice_toPlane] at hh
    rw [hh, add_sub_cancel_right]
  rw [toPlane_add, he, polyTermOn_shift]

include h

private theorem polySummand_shift (j k : ℕ) (r : Fin k → Site 0 0 × Site 0 0)
    (x : Lattice) (P : Finset Lattice)
    {i₁ : Decidable (blocksOf D.g Periods.plane Periods.plane
        (Periods.plane.sites ((X).polyEdges r (x + d))) = P.image (siteShift a))}
    {i₂ : Decidable (blocksOf D.g Periods.plane Periods.plane
        (Periods.plane.sites ((X).polyEdges r x)) = P)} :
    @ite ℝ _ i₁
      (D.poly j k r * (X).graphMask s' ((X).polyEdges r (x + d)) *
        polyTermOn D.sym r (toPlane (x + d)) (Periods.plane.extend (s').q)) 0 =
    @ite ℝ _ i₂
      (D.poly j k r * (X).graphMask s ((X).polyEdges r x) *
        polyTermOn D.sym r (toPlane x) (Periods.plane.extend s.q)) 0 := by
  have hp : blocksOf D.g Periods.plane Periods.plane
      (Periods.plane.sites ((X).polyEdges r (x + d))) = P.image (siteShift a) ↔
      blocksOf D.g Periods.plane Periods.plane (Periods.plane.sites ((X).polyEdges r x)) = P := by
    rw [polyEdges_shift a r x, sites_shift, blocksOf_shift h.grid]
    exact (Finset.image_injective (siteShift_injective a)).eq_iff
  by_cases hh : blocksOf D.g Periods.plane Periods.plane
      (Periods.plane.sites ((X).polyEdges r x)) = P
  · rw [ite_eq_left (hp.2 hh), ite_eq_left hh, polyEdges_shift a r x, graphMask_shift a s,
      polyValue_shift a s r x]
  · rw [ite_eq_right (fun h => hh (hp.1 h)), ite_eq_right hh]

theorem polyExp_shift (j : ℕ) (o : Lattice) (P : Finset Lattice) :
    (X).polyExp s' j (o + a) (P.image (siteShift a)) = (X).polyExp s j o P := by
  unfold StepOn.polyExp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro k _
  have hsites : (X).sites {o + a} = ((X).sites {o}).image (siteShift d) := by
    simp only [StepOn.sites]
    rw [← Finset.image_singleton (f := siteShift a), sitesOf_shift]
  rw [hsites, Finset.sum_image (fun _ _ _ _ he => siteShift_injective d he)]
  apply congrArg (fun z : ℝ => D.b ^ ((k.2 : ℤ) - k.1) * z)
  apply Finset.sum_congr rfl
  intro x _
  apply tsum_congr
  intro r
  exact polySummand_shift (F := F) (K := K) h a s k.1 k.2 r x P

theorem smoothExp_shift (hFK : IsSymmetricPair D.sym F K) (o : Lattice) (P : Finset Lattice) :
    (X).smoothExp s' (o + a) (P.image (siteShift a)) = (X).smoothExp s o P := by
  classical
  have hs : (X).sites {o + a} = ((X).sites {o}).image (siteShift d) := by
    simp only [StepOn.sites]
    rw [← Finset.image_singleton (f := siteShift a), sitesOf_shift]
  unfold StepOn.smoothExp
  rw [hs, Finset.sum_image (fun _ _ _ _ he => siteShift_injective d he)]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_filter]
  rw [show (X).sites (P.image (siteShift a)) = ((X).sites P).image (siteShift d) from
    sitesOf_shift D.g a P, Finset.powerset_image,
    Finset.sum_image (fun _ _ _ _ he => Finset.image_injective (siteShift_injective d) he)]
  apply Finset.sum_congr rfl
  intro Q _
  have hQ : blocksOf D.g Periods.plane Periods.plane (Q.image (siteShift d)) =
      P.image (siteShift a) ↔ blocksOf D.g Periods.plane Periods.plane Q = P := by
    rw [blocksOf_shift h.grid]
    exact (Finset.image_injective (siteShift_injective a)).eq_iff
  by_cases hP : blocksOf D.g Periods.plane Periods.plane Q = P
  · have hP' := hQ.2 hP
    simp only [hP, hP', ite_true]
    rw [edges_shift, Finset.powerset_image, Finset.sum_image
      (fun _ _ _ _ he => Finset.image_injective (edgeShift_injective d) he)]
    apply Finset.sum_congr rfl
    intro E _
    rw [graphMask_shift a s]
    have hf := (hFK.translate d x Q E (s').q).1
    simpa only [shiftState, siteShift, edgeShift, add_sub_cancel_right] using
      congrArg (fun v => ((X).graphMask s E : 𝕜) * v) hf
  · have hP' : ¬ blocksOf D.g Periods.plane Periods.plane (Q.image (siteShift d)) =
        P.image (siteShift a) := fun hh => hP (hQ.1 hh)
    simp only [hP,hP',ite_false]

end SigmaModel.ExpTranslation
