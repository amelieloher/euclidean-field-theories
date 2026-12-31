module

public import SigmaModel.Proofs.Exp.Translation.Geometry

/-!
# Translation of selection validity and weights' guards (L1485–L1486, L1752).
-/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

theorem shift_mem (g : StepGrid) (a : Lattice) (C : Finset (StepLabel Lattice Lattice))
    (l : StepLabel Lattice Lattice) :
    shiftLabel g a l ∈ C.image (shiftLabel g a) ↔ l ∈ C := by
  classical
  have hi : Function.Injective (shiftLabel g a) :=
    (show Function.LeftInverse (shiftLabel g (-a)) (shiftLabel g a) from
      CountRawKept.shiftLabel_inv g a).injective
  simp only [Finset.mem_image, hi.eq_iff, exists_eq_right]

theorem site_image_surjective (a : Lattice) :
    Function.Surjective (fun P : Finset Lattice => P.image (siteShift a)) := by
  classical
  intro P
  refine ⟨P.image (siteShift (-a)), ?_⟩
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa [siteShift] using hz
  · intro hx
    exact ⟨x + -a, ⟨x, hx, rfl⟩, by simp [siteShift]⟩

theorem edge_image_surjective (a : Lattice) :
    Function.Surjective (fun P : Finset (EdgeOf Lattice) => P.image (edgeShift a)) := by
  classical
  intro P
  refine ⟨P.image (edgeShift (-a)), ?_⟩
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa [edgeShift] using hz
  · intro hx
    exact ⟨edgeShift (-a) x, ⟨x, hx, rfl⟩, by simp [edgeShift]⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K

private theorem valid_shift_forward (a : Lattice) (C : Finset (StepLabel Lattice Lattice))
    (hc : (X).ValidSel C) : (X).ValidSel (C.image (shiftLabel D.g a)) := by
  classical
  let d := D.g.mat *ᵥ a
  let E := (Equiv.addRight d).prodCongr (Equiv.refl (Fin 2))
  let e := Equiv.addRight a
  have m := shift_mem D.g a C
  have old_mem (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) :
      StepLabel.old (P.image (siteShift d)) (J.image (edgeShift d)) ∈
        C.image (shiftLabel D.g a) ↔ StepLabel.old P J ∈ C := by
    have hm := m (.old P J)
    simp only [shiftLabel, StepLabel.map] at hm
    convert hm using 3 <;> try rfl
    all_goals
      apply Finset.ext
      intro x
      simp only [Finset.mem_image, siteShift, edgeShift]
      rfl
  have fine_mem (i : EdgeOf Lattice) (b : Bool) :
      StepLabel.fineMark (E i) b ∈ C.image (shiftLabel D.g a) ↔
        StepLabel.fineMark i b ∈ C := m (.fineMark i b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨i, rfl⟩ := E.surjective i
    simpa only [fine_mem] using hc.declared i
  · intro P J hPJ
    obtain ⟨P, rfl⟩ := site_image_surjective d P
    obtain ⟨J, rfl⟩ := edge_image_surjective d J
    obtain ⟨hj, hp⟩ := hc.old P J ((old_mem P J).1 hPJ)
    refine ⟨hj.image _, ?_⟩
    rw [sites_shift]
    exact Finset.image_subset_image hp
  · intro P J P' J' hPJ hPJ' hne
    obtain ⟨P, rfl⟩ := site_image_surjective d P
    obtain ⟨J, rfl⟩ := edge_image_surjective d J
    obtain ⟨P', rfl⟩ := site_image_surjective d P'
    obtain ⟨J', rfl⟩ := edge_image_surjective d J'
    have h := hc.disjoint P J P' J' ((old_mem _ _).1 hPJ) ((old_mem _ _).1 hPJ')
      (fun he => hne (congrArg (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
        (p.1.image (siteShift d), p.2.image (edgeShift d))) he))
    rw [Finset.disjoint_left] at h ⊢
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z', hz', he⟩ := Finset.mem_image.mp hx'
    exact h hz ((siteShift_injective d he) ▸ hz')
  · intro i
    obtain ⟨i, rfl⟩ := E.surjective i
    rw [fine_mem, hc.assigned]
    constructor
    · rintro ⟨P, J, hPJ, hi⟩
      exact ⟨_, _, (old_mem P J).2 hPJ, Finset.mem_image_of_mem _ hi⟩
    · rintro ⟨P, J, hPJ, hi⟩
      obtain ⟨P, rfl⟩ := site_image_surjective d P
      obtain ⟨J, rfl⟩ := edge_image_surjective d J
      refine ⟨P, J, (old_mem P J).1 hPJ, ?_⟩
      change edgeShift d i ∈ J.image (edgeShift d) at hi
      simpa only [Finset.mem_image, (edgeShift_injective d).eq_iff, exists_eq_right] using hi
  · intro κ o P r r' hr hr'
    obtain ⟨o, rfl⟩ := e.surjective o
    obtain ⟨P, rfl⟩ := site_image_surjective a P
    have ht (r : Fin 3) : StepLabel.term κ (o + a) (P.image (siteShift a)) r ∈
        C.image (shiftLabel D.g a) ↔ StepLabel.term κ o P r ∈ C := by
      have hm := m (.term κ o P r)
      simp only [shiftLabel, StepLabel.map] at hm
      convert hm using 3 <;> try rfl
      apply Finset.ext
      intro x
      simp only [Finset.mem_image, siteShift]
    exact hc.power κ o P r r' ((ht r).1 hr) ((ht r').1 hr')

theorem valid_shift (a : Lattice) (C : Finset (StepLabel Lattice Lattice)) :
    (X).ValidSel (C.image (shiftLabel D.g a)) ↔ (X).ValidSel C := by
  classical
  refine ⟨fun h => ?_, valid_shift_forward a C⟩
  have hh := valid_shift_forward (-a) _ h
  have he : (C.image (shiftLabel D.g a)).image (shiftLabel D.g (-a)) = C := by
    rw [Finset.image_image]
    have hf : shiftLabel D.g (-a) ∘ shiftLabel D.g a = id := by
      funext l
      exact CountRawKept.shiftLabel_inv D.g a l
    rw [hf, Finset.image_id]
  rwa [he] at hh


theorem anchor_shift (hg : D.g.IsLawful) (a : Lattice)
    (C : Finset (StepLabel Lattice Lattice)) (hc : (X).ValidSel C)
    (l : StepLabel Lattice Lattice) (hl : l ∈ C) (o : Lattice) :
    (X).anchor (shiftLabel D.g a l) (o + a) = (X).anchor l o := by
  classical
  have hb (x : Lattice) :
      Periods.plane.blockOf D.g Periods.plane (x + D.g.mat *ᵥ a) =
        Periods.plane.blockOf D.g Periods.plane x + a := hg.index_add x a
  have he (e : EdgeOf Lattice) :
      endWeight D.g Periods.plane Periods.plane (edgeShift (D.g.mat *ᵥ a) e) (o + a) =
        endWeight D.g Periods.plane Periods.plane e o := by
    simp only [endWeight, tip_shift, hb, add_right_cancel_iff, edgeShift]
    split_ifs <;> simp_all
  have hf (f : EdgeOf Lattice) :
      coarseEndWeight Periods.plane (edgeShift a f) (o + a) =
        coarseEndWeight Periods.plane f o := by
    simp only [coarseEndWeight, tip_shift, add_right_cancel_iff, edgeShift]
    split_ifs <;> simp_all
  cases l with
  | old P J =>
    have hP : P.Nonempty := by
      obtain ⟨⟨e, he⟩, hs⟩ := hc.old P J hl
      refine ⟨e.1, hs ?_⟩
      simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨e, he, rfl⟩
    have hp := place_shift (F := F) (K := K) hg a (.old P J)
      (by intro P' J' h; cases h; exact hP)
    simp only [shiftLabel, StepLabel.map, StepOn.anchor] at hp ⊢
    rw [hp, Finset.card_image_of_injective _ (siteShift_injective a)]
    simp only [Finset.mem_image, siteShift, add_right_cancel_iff, exists_eq_right]
    split_ifs <;> simp_all
  | prof p =>
    cases p with
    | inl e => exact he e
    | inr Y =>
      simp only [shiftLabel, StepLabel.map, Sum.map_inr, StepOn.anchor, add_right_cancel_iff]
      split_ifs <;> rfl
  | _ => simp only [shiftLabel, StepLabel.map, StepOn.anchor, he, hf, add_right_cancel_iff] <;>
      split_ifs <;> simp_all

theorem supportUnion_shift (hg : D.g.IsLawful) (a : Lattice)
    (C : Finset (StepLabel Lattice Lattice)) (hc : (X).ValidSel C) :
    Bg.Polymer.supportUnion (X).supp (C.image (shiftLabel D.g a)) =
      (Bg.Polymer.supportUnion (X).supp C).image (siteShift a) := by
  classical
  simp only [Bg.Polymer.supportUnion, Finset.biUnion_image, Finset.image_biUnion]
  ext x
  simp only [Finset.mem_biUnion]
  exact exists_congr fun l => and_congr_right fun hl => by rw [supp_shift hg a hc l hl]

end SigmaModel.ExpTranslation




