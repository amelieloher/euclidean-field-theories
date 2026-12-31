module

public import SigmaModel.Proofs.Stiff.ClusterIncrement.Geometry

/-!
# `ClusterIncrement` (P2:L2833–2841, the energy)

The changed blocks are those within distance `r` of `A`. Their connected components are changed
one after the other. For one component `C`, `GluedFineMatch` matches the fine sites about the
blocks of `C`, and `IncrementMatch` bounds the difference of the two increments by the number of
fine sites over `C` times `exp (-η (L s / 4))`. The components partition the fine sites over the
changed set.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.ClusterIncrement SigmaModel.HistoryMatchedIncrement

/-- The change of one connected set of blocks changes the two energies by almost the same
amount. -/
private theorem ClusterIncrement.component (hfine : GluedFineMatch.Stmt) {n : ℕ}
    {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L) {τ η : ℝ} {s₀ : ℕ}
    {same : Bool} {U : Config g.X n → ℝ} {U' : Config g'.X n → ℝ}
    (hinc : IncrementMatch same τ 1 η s₀ U U') {A : Finset g.Y} {A' : Finset g'.Y} {s r : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = same) (hs : 16 ≤ s) (hr : 4*r ≤ s)
    (hs₀ : s₀ ≤ g.L*s/4) (hsame : same = true → g.fine = g'.fine ∧ g.coarse = g'.coarse)
    (hcross : same = false → g.fine ≤ g'.fine ∧ g.coarse ≤ g'.coarse ∧ g'.remainder = 0)
    (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets)
    {q : Bool → Config g.X n} {q' : Bool → Config g'.X n}
    (hq : ∀ t, q t ∈ chart τ ∧ q' t ∈ chart τ)
    (hag : ∀ x, g.index x ∉ neighbourhood A r → q true x = q false x)
    (hag' : ∀ x, g'.index x ∉ neighbourhood A' r → q' true x = q' false x)
    (hmatch : ∀ (t : Bool) (x : {x : g.X // g.index x ∈ neighbourhood A s}),
      g.index x.val ∈ neighbourhood A (3*s/4) → q t x.val = q' t (P.fine x).val)
    (S C : Finset g.Y) (hSN : S ⊆ neighbourhood A r)
    (hS : ∀ U ∈ S, ∀ W ∈ neighbourhood A r, siteDist U W ≤ 1 → W ∈ S)
    (hCne : C.Nonempty) (hCS : C ⊆ S) (hC : BlockConnected C)
    (hrest : ∀ U ∈ S \ C, ∀ W ∈ neighbourhood A r, siteDist U W ≤ 1 → W ∈ S \ C) :
    |(U (mix g.index S (q false) (q true)) - U (mix g.index (S \ C) (q false) (q true))) -
      (U' (mix g'.index (S.image (siteMap m)) (q' false) (q' true)) -
        U' (mix g'.index ((S \ C).image (siteMap m)) (q' false) (q' true)))| ≤
      (Finset.univ.filter fun x : g.X => g.index x ∈ C).card *
        Real.exp (-η * ((g.L*s/4 : ℕ) : ℝ)) := by
  have hrs : r + 1 ≤ s := by omega
  have hrs' : r ≤ s := by omega
  set F : Finset g.X := Finset.univ.filter fun x => g.index x ∈ C with hFdef
  have hF (x : g.X) : x ∈ F ↔ g.index x ∈ C := by simp [hFdef]
  have hFne : F.Nonempty := by
    obtain ⟨Y, hY⟩ := hCne
    obtain ⟨x, hx⟩ := block_nonempty g hg Y
    exact ⟨x, (hF x).mpr (hx ▸ hY)⟩
  have hCnbhd : C ⊆ neighbourhood A (s/4) :=
    (hCS.trans hSN).trans (nbhd_mono (by omega))
  obtain ⟨F', m', hm', hlift⟩ := hfine g g' hg hg' hL A A' s m hs
    (fun h => hsame (hm ▸ h)) (fun h => hcross (hm ▸ h)) P hP C hCnbhd hC F hFne
    (fun x hx => (hF x).mp hx)
  have hinS {S₀ : Finset g.Y} (h₀ : S₀ ⊆ neighbourhood A r) : S₀ ⊆ neighbourhood A s :=
    h₀.trans (nbhd_mono hrs')
  -- The two mixed fields agree at matched sites.
  have hagree (S₀ : Finset g.Y) (h₀ : S₀ ⊆ neighbourhood A r) :
      m'.agree (mix g.index S₀ (q false) (q true))
        (mix g'.index (S₀.image (siteMap m)) (q' false) (q' true)) := by
    intro x
    obtain ⟨h34, hx, he⟩ := hlift x
    have hidx : g'.index (P.fine ⟨x.val, hx⟩).val = siteMap m (g.index x.val) := by
      rw [P.fine_block, siteMap_coe m ⟨g.index x.val, hx⟩]
    have hiff : siteMap m (g.index x.val) ∈ S₀.image (siteMap m) ↔ g.index x.val ∈ S₀ := by
      refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
      obtain ⟨Z, hZ, hZe⟩ := Finset.mem_image.mp h
      exact siteMap_injOn m (hinS h₀ hZ) hx hZe ▸ hZ
    unfold mix
    simp only [he, hidx, hiff]
    split_ifs
    · exact hmatch true ⟨x.val, hx⟩ h34
    · exact hmatch false ⟨x.val, hx⟩ h34
  -- The fine sites over the matched blocks belong to the matched set.
  have hmemF' (y : g'.X) (hy : g'.index y ∈ C.image (siteMap m)) : y ∈ F' := by
    obtain ⟨Z, hZ, hZe⟩ := Finset.mem_image.mp hy
    have hZr : Z ∈ neighbourhood A r := hSN (hCS hZ)
    have hys : g'.index y ∈ neighbourhood A' s := by
      refine nbhd_mono hrs' ?_
      rw [← hZe, ← image_nbhd m hrs']
      exact Finset.mem_image_of_mem _ hZr
    set x := P.fine.symm ⟨y, hys⟩ with hxdef
    have hPx : P.fine x = ⟨y, hys⟩ := P.fine.apply_symm_apply _
    have hxZ : g.index x.val = Z := by
      refine siteMap_injOn m x.property (nbhd_mono hrs' hZr) ?_
      rw [hZe, siteMap_coe m ⟨g.index x.val, x.property⟩, ← P.fine_block, hPx]
    have hxF : x.val ∈ F := (hF _).mpr (hxZ ▸ hZ)
    have hx0 : x.val ∈ neighbourhood F (g.L*s/4) :=
      mem_nbhd.mpr ⟨x.val, hxF, by rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl]; omega⟩
    obtain ⟨_, hx, he⟩ := hlift ⟨x.val, hx0⟩
    have h := (m'.changed ⟨x.val, hx0⟩).mp hxF
    rw [he] at h
    change (P.fine x).val ∈ F' at h
    rwa [hPx] at h
  have hchart (S₀ : Finset g.Y) (h₀ : S₀ ⊆ neighbourhood A r)
      (hc : ∀ U ∈ S₀, ∀ W ∈ neighbourhood A r, siteDist U W ≤ 1 → W ∈ S₀) :
      mix g.index S₀ (q false) (q true) ∈ chart τ ∧
        mix g'.index (S₀.image (siteMap m)) (q' false) (q' true) ∈ chart τ :=
    ⟨mix_mem_chart hg (hq false).1 (hq true).1 _ _ hc hag,
      mix_mem_chart hg' (hq false).2 (hq true).2 _ _ (closed_image m hrs S₀ h₀ hc) hag'⟩
  have hdiff : S \ C ⊆ neighbourhood A r := Finset.sdiff_subset.trans hSN
  have h := hinc F F' (g.L*s/4) hs₀ m' (hm'.trans hm) _ _ _ _
    (hchart _ hdiff hrest).1 (hchart S hSN hS).1 (hchart _ hdiff hrest).2 (hchart S hSN hS).2
    (fun x hx => by
      have hxC : g.index x ∉ C := fun h => hx ((hF x).mpr h)
      simp [mix, Finset.mem_sdiff, hxC])
    (fun y hy => by
      have hiff : g'.index y ∈ (S \ C).image (siteMap m) ↔ g'.index y ∈ S.image (siteMap m) := by
        refine ⟨fun h => Finset.image_subset_image Finset.sdiff_subset h, fun h => ?_⟩
        obtain ⟨Z, hZ, hZe⟩ := Finset.mem_image.mp h
        refine Finset.mem_image.mpr ⟨Z, Finset.mem_sdiff.mpr ⟨hZ, fun hZC => hy ?_⟩, hZe⟩
        exact hmemF' y (Finset.mem_image.mpr ⟨Z, hZC, hZe⟩)
      simp only [mix, hiff])
    (hagree _ hdiff) (hagree S hSN)
  rwa [one_mul] at h

/-- P2:L2833–2841 for the energy, from the match of fine sites about connected sets of blocks. -/
theorem ClusterIncrement.proof_of (hfine : GluedFineMatch.Stmt) : ClusterIncrement.Stmt := by
  intro n g g' hg hg' hL τ η s₀ same U U' _ _ hinc A A' s r m hm hs hr hs₀ hsame hcross P hP
    q q' hq hag hag' hmatch
  have hrs : r ≤ s := by omega
  set e := Real.exp (-η * ((g.L*s/4 : ℕ) : ℝ))
  let V (S : Finset g.Y) : Config g.X n := mix g.index S (q false) (q true)
  let V' (S : Finset g.Y) : Config g'.X n :=
    mix g'.index (S.image (siteMap m)) (q' false) (q' true)
  let k (S : Finset g.Y) : ℕ := (Finset.univ.filter fun x : g.X => g.index x ∈ S).card
  have main (S : Finset g.Y) : S ⊆ neighbourhood A r →
      (∀ U ∈ S, ∀ W ∈ neighbourhood A r, siteDist U W ≤ 1 → W ∈ S) →
      |(U (V S) - U (q false)) - (U' (V' S) - U' (q' false))| ≤ k S * e := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSN hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · have h₁ : V ∅ = q false := funext fun x => by simp [V, mix]
        have h₂ : V' ∅ = q' false := funext fun x => by simp [V', mix]
        simp [h₁, h₂, k]
      obtain ⟨C, hCne, hCS, hC, hrest⟩ := split_component _ S hne hS
      have h₁ := ih _ (Finset.sdiff_ssubset hCS hCne) (Finset.sdiff_subset.trans hSN) hrest
      have h₂ : |(U (V S) - U (V (S \ C))) - (U' (V' S) - U' (V' (S \ C)))| ≤ k C * e :=
        ClusterIncrement.component hfine hg hg' hL hinc m hm hs hr hs₀ hsame hcross P hP
          hq hag hag' hmatch S C hSN hS hCne hCS hC hrest
      have hk : k S = k (S \ C) + k C := by
        dsimp only [k]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          have := @hCS (g.index x)
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff]
          tauto
        · refine Finset.disjoint_filter.mpr fun x _ h => ?_
          exact (Finset.mem_sdiff.mp h).2
      calc |(U (V S) - U (q false)) - (U' (V' S) - U' (q' false))|
          = |((U (V (S \ C)) - U (q false)) - (U' (V' (S \ C)) - U' (q' false))) +
              ((U (V S) - U (V (S \ C))) - (U' (V' S) - U' (V' (S \ C))))| := by
            congr 1
            ring
        _ ≤ k (S \ C) * e + k C * e := (abs_add_le _ _).trans (add_le_add h₁ h₂)
        _ = k S * e := by
          rw [hk, Nat.cast_add, add_mul]
  have h := main _ subset_rfl fun _ _ W hW _ => hW
  have h₁ : V (neighbourhood A r) = q true := funext fun x => by
    by_cases hx : g.index x ∈ neighbourhood A r
    · simp [V, mix, hx]
    · simp [V, mix, hx, hag x hx]
  have h₂ : V' (neighbourhood A r) = q' true := funext fun x => by
    dsimp only [V']
    rw [image_nbhd m hrs]
    by_cases hx : g'.index x ∈ neighbourhood A' r
    · simp [mix, hx]
    · simp [mix, hx, hag' x hx]
  rwa [h₁, h₂] at h

end SigmaModel
