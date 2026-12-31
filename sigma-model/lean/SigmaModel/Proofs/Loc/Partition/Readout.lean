module

public import SigmaModel.Statements.Loc.RegionTree
public import SigmaModel.Proofs.Obs.Loads.Distance

/-!
Readout of the filled fields for `LocCoverPartition` (L2878–L2884, L2897–L2902, L2960).
-/

@[expose] public section

open scoped Classical

namespace SigmaModel.LocPartitionProof

open Finset

variable {G : Type} {n : ℕ}

noncomputable def field (A : Finset (Finset G))
    (fill : Finset G → Config G n → Config G n) (S : Finset (Finset G))
    (q : Config G n) : Config G n :=
  locFillOutside fill (A \ S).toList q

noncomputable def touches (A : Finset (Finset G)) (P : Finset G) : Finset (Finset G) :=
  A.filter fun a => (a ∩ P).Nonempty

noncomputable def owners [AddCommGroup G] (T : Periods G) (A : Finset (Finset G))
    (J : Finset (EdgeOf G)) : Finset (Finset G) :=
  A.filter fun a => ∃ e ∈ J, e.1 ∈ a ∧ T.tip e ∈ a

private theorem foldl_apply {R : List (Finset G)} (fill : Finset G → Config G n → Config G n)
    (q r : Config G n) (x : G) (h : ∀ a ∈ R, x ∉ a) :
    (R.foldl (fun r a y => if y ∈ a then fill a q y else r y) r) x = r x := by
  induction R generalizing r with
  | nil => rfl
  | cons a R ih =>
    rw [List.foldl_cons, ih _ (fun b hb => h b (List.mem_cons_of_mem a hb))]
    exact ite_eq_right (h a (List.mem_cons_self ..))

private theorem foldl_apply_mem {R : List (Finset G)}
    (fill : Finset G → Config G n → Config G n) (q r : Config G n)
    {x : G} {a : Finset G} (ha : a ∈ R) (hx : x ∈ a)
    (h : ∀ b ∈ R, x ∈ b → b = a) :
    (R.foldl (fun r a y => if y ∈ a then fill a q y else r y) r) x = fill a q x := by
  induction R generalizing r with
  | nil => simp at ha
  | cons b R ih =>
    rw [List.foldl_cons]
    by_cases hr : a ∈ R
    · exact ih _ hr (fun c hc => h c (List.mem_cons_of_mem b hc))
    · have he : a = b := (List.mem_cons.mp ha).resolve_right hr
      rw [foldl_apply _ _ _ _ (fun c hc hxc => hr (h c (List.mem_cons_of_mem b hc) hxc ▸ hc))]
      simp [← he, hx]

theorem field_apply_of_forall_notMem {A S : Finset (Finset G)}
    {fill : Finset G → Config G n → Config G n} {q : Config G n} {x : G}
    (h : ∀ a ∈ A \ S, x ∉ a) :
    field A fill S q x = q x :=
  foldl_apply _ _ _ _ (fun a ha => h a (mem_toList.mp ha))

theorem field_apply_of_mem {A S : Finset (Finset G)}
    {fill : Finset G → Config G n → Config G n} {q : Config G n} {x : G} {a : Finset G}
    (hd : (A : Set (Finset G)).PairwiseDisjoint id) (ha : a ∈ A \ S) (hx : x ∈ a) :
    field A fill S q x = fill a q x := by
  refine foldl_apply_mem _ _ _ (mem_toList.mpr ha) hx (fun b hb hxb => ?_)
  by_contra hne
  exact disjoint_left.mp
    (hd (mem_sdiff.mp (mem_toList.mp hb)).1 (mem_sdiff.mp ha).1 hne) hxb hx

variable [AddCommGroup G] [Fintype G] {T : Periods G} {A : Finset (Finset G)}

omit [Fintype G] in
private theorem tip_dist_le (e : EdgeOf G) : T.graphDist e.1 (T.tip e) ≤ 1 := by
  rw [← ObsLoads.stepNorm_unit e.2]
  apply ObsLoads.graphDist_le
  simp [Periods.tip, Periods.step]

omit [Fintype G] in
theorem disjoint_of_separated {m : ℕ}
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, 3 * m < T.graphDist x y) :
    (A : Set (Finset G)).PairwiseDisjoint id := by
  intro a ha b hb hne
  refine disjoint_left.mpr (fun x hxa hxb => ?_)
  simpa [ObsLoads.graphDist_self] using hsep a ha b hb hne x hxa x hxb

omit [Fintype G] in
private theorem not_mem_other_end {m : ℕ} (hm : 1 ≤ m)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, 3 * m < T.graphDist x y)
    {a b : Finset G} (ha : a ∈ A) (hb : b ∈ A) {e : EdgeOf G}
    (hea : e.1 ∈ a ∨ T.tip e ∈ a) (h : a ≠ b) :
    e.1 ∉ b ∧ T.tip e ∉ b := by
  have he := tip_dist_le (T := T) e
  rcases hea with hx | hx
  · exact ⟨fun hy => by
      simpa [ObsLoads.graphDist_self] using hsep a ha b hb h e.1 hx e.1 hy,
      fun hy => by have := hsep a ha b hb h e.1 hx (T.tip e) hy; omega⟩
  · exact ⟨fun hy => by
      have := hsep b hb a ha h.symm e.1 hy (T.tip e) hx
      omega,
      fun hy => by
        simpa [ObsLoads.graphDist_self] using hsep a ha b hb h (T.tip e) hx (T.tip e) hy⟩

private theorem long_mem_marks {q base : Config G n} {ε u : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 < u) (hq : LocRegionNear base q ε u)
    {e : EdgeOf G} (he : u < ‖T.diff q e‖) :
    e ∈ locMarks T base ε u := by
  have hadd : T.diff q e = T.diff base e +
      (((q (T.tip e) : Amb n) - base (T.tip e)) - ((q e.1 : Amb n) - base e.1)) := by
    unfold Periods.diff
    abel
  let a : Amb n := (q (T.tip e) : Amb n) - base (T.tip e)
  let b : Amb n := (q e.1 : Amb n) - base e.1
  have ha : ‖a‖ ≤ ε * u / 8 := hq (T.tip e)
  have hb : ‖b‖ ≤ ε * u / 8 := hq e.1
  have hab : ‖a - b‖ ≤ ε * u / 8 + ε * u / 8 :=
    (norm_sub_le a b).trans (add_le_add ha hb)
  have hdist : ‖T.diff q e‖ ≤ ‖T.diff base e‖ + (ε * u / 8 + ε * u / 8) := by
    change T.diff q e = T.diff base e + (a - b) at hadd
    rw [hadd]
    exact (norm_add_le (T.diff base e) (a - b)).trans (add_le_add_right hab _)
  have hmul := mul_le_mul_of_nonneg_right hε1 hu.le
  have hnonneg : 0 ≤ ε * u := mul_nonneg hε.le hu.le
  simp only [locMarks, mem_filter, mem_univ, true_and]
  linarith

theorem long_field_iff {m : ℕ} (hm : 1 ≤ m)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, 3 * m < T.graphDist x y)
    {ε u : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 < u)
    {base q : Config G n} (hq : LocRegionNear base q ε u)
    (hmarks : ∀ e ∈ locMarks T base ε u, ∃ a ∈ A, e.1 ∈ a ∧ T.tip e ∈ a)
    {fill : Finset G → Config G n → Config G n}
    (hfill : ∀ a ∈ A, T.IsShortFilling a u q (fill a q))
    {S : Finset (Finset G)} (hS : S ⊆ A) (e : EdgeOf G) :
    u < ‖T.diff (field A fill S q) e‖ ↔
      u < ‖T.diff q e‖ ∧ ∃ a ∈ S, e.1 ∈ a ∧ T.tip e ∈ a := by
  have hd := disjoint_of_separated hsep
  by_cases hf : ∃ a ∈ A \ S, e.1 ∈ a ∨ T.tip e ∈ a
  · obtain ⟨a, ha, he⟩ := hf
    have hval (x : G) (hx : x = e.1 ∨ x = T.tip e) :
        field A fill S q x = fill a q x := by
      by_cases hxa : x ∈ a
      · exact field_apply_of_mem hd ha hxa
      · rw [field_apply_of_forall_notMem (fun b hb hxb => ?_),
          (hfill _ (mem_sdiff.mp ha).1).1 hxa]
        have hne : a ≠ b := fun h => hxa (h.symm ▸ hxb)
        obtain ⟨h₁, h₂⟩ := not_mem_other_end hm hsep (mem_sdiff.mp ha).1
          (mem_sdiff.mp hb).1 he hne
        rcases hx with rfl | rfl
        · exact h₁ hxb
        · exact h₂ hxb
    have hdiff : T.diff (field A fill S q) e = T.diff (fill a q) e := by
      simp only [Periods.diff, hval _ (Or.inl rfl), hval _ (Or.inr rfl)]
    rw [hdiff]
    refine iff_of_false (not_lt_of_ge ((hfill a (mem_sdiff.mp ha).1).2 e he |>.le.trans ?_)) ?_
    · linarith
    · rintro ⟨_, b, hb, hb₁, hb₂⟩
      have hne : a ≠ b := fun h => (mem_sdiff.mp ha).2 (h.symm ▸ hb)
      exact (not_mem_other_end hm hsep (mem_sdiff.mp ha).1 (hS hb) he hne).1 hb₁
  · have hdiff : T.diff (field A fill S q) e = T.diff q e := by
      unfold Periods.diff
      rw [field_apply_of_forall_notMem (fun a ha h => hf ⟨a, ha, Or.inr h⟩),
        field_apply_of_forall_notMem (fun a ha h => hf ⟨a, ha, Or.inl h⟩)]
    rw [hdiff]
    refine ⟨fun hl => ⟨hl, ?_⟩, And.left⟩
    obtain ⟨a, ha, hx, hy⟩ := hmarks e (long_mem_marks hε hε1 hu hq hl)
    exact ⟨a, by by_contra hn; exact hf ⟨a, mem_sdiff.mpr ⟨ha, hn⟩, Or.inl hx⟩, hx, hy⟩


omit [Fintype G] in
theorem weight_readout {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) (hd : (A : Set (Finset G)).PairwiseDisjoint id)
    {fill : Finset G → Config G n → Config G n}
    (hfill : ∀ a ∈ A, ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a))
    (P : Finset G) (J : Finset (EdgeOf G)) (S R : Finset (Finset G))
    {q q' : Config G n}
    (hS : ∀ a ∈ touches A P, a ∈ S ↔ a ∈ R)
    (heq : Set.EqOn q q' ((P : Set G) ∪ ⋃ a ∈ touches A P, T.locBoundary a)) :
    K P J (field A fill S q) = K P J (field A fill R q') := by
  apply hK.isLocal P J
  intro x hx
  by_cases h : ∃ a ∈ A \ S, x ∈ a
  · obtain ⟨a, ha, hxa⟩ := h
    have hat : a ∈ touches A P := mem_filter.mpr
      ⟨(mem_sdiff.mp ha).1, x, mem_inter.mpr ⟨hxa, hx⟩⟩
    have haR : a ∈ A \ R := mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,
      fun hr => (mem_sdiff.mp ha).2 ((hS a hat).mpr hr)⟩
    rw [field_apply_of_mem hd ha hxa, field_apply_of_mem hd haR hxa]
    exact hfill a (mem_sdiff.mp ha).1 x hxa
      (fun y hy => heq (Or.inr (Set.mem_iUnion₂.mpr ⟨a, hat, hy⟩)))
  · rw [field_apply_of_forall_notMem (fun a ha hxa => h ⟨a, ha, hxa⟩),
      field_apply_of_forall_notMem (fun a ha hxa => ?_)]
    · exact heq (Or.inl hx)
    · have hat : a ∈ touches A P := mem_filter.mpr
        ⟨(mem_sdiff.mp ha).1, x, mem_inter.mpr ⟨hxa, hx⟩⟩
      exact h ⟨a, mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,
        fun hs => (mem_sdiff.mp ha).2 ((hS a hat).mp hs)⟩, hxa⟩

omit [Fintype G] in
theorem active_owners {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) (hd : (A : Set (Finset G)).PairwiseDisjoint id)
    {q r : Config G n} {S : Finset (Finset G)} (hS : S ⊆ A)
    (hlong : ∀ e, u < ‖T.diff r e‖ ↔
      u < ‖T.diff q e‖ ∧ ∃ a ∈ S, e.1 ∈ a ∧ T.tip e ∈ a)
    {P : Finset G} {J : Finset (EdgeOf G)} (h : K P J r ≠ 0) :
    (owners T A J).Nonempty ∧ owners T A J ⊆ touches A P ∩ S := by
  obtain ⟨⟨e, he⟩, hP, _, hJ⟩ := hK.active P J r h
  have hown f hf := ((hlong f).mp (hJ f hf)).2
  obtain ⟨a, ha, hx, hy⟩ := hown e he
  refine ⟨⟨a, mem_filter.mpr ⟨hS ha, e, he, hx, hy⟩⟩, ?_⟩
  intro b hb
  obtain ⟨hbA, f, hf, hfx, _⟩ := mem_filter.mp hb
  obtain ⟨c, hc, hcx, _⟩ := hown f hf
  have hbc : b = c := by
    by_contra hne
    exact disjoint_left.mp (hd hbA (hS hc) hne) hfx hcx
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hbA, f.1,
    mem_inter.mpr ⟨hfx, hP (mem_union_left _ (mem_image_of_mem _ hf))⟩⟩, hbc ▸ hc⟩

end SigmaModel.LocPartitionProof

