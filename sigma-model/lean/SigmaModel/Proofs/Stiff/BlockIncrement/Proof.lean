module

public import SigmaModel.Statements.Stiff.MatchedEnergyParts
public import SigmaModel.Proofs.Stiff.ClusterIncrement.Geometry

/-!
# `BlockIncrement` (P2:L2452–2457), from `BlockFineMatch`

A change of the fine spins over the changed blocks `A` changes two matched energies by almost the
same amount. The connected components of `A` are changed one after the other. For one component
`B`, `BlockFineMatch` matches the fine sites over `B` with margin `L(s-2)/2`, and `IncrementMatch`
bounds the difference of the two increments by `C` times the number of fine sites over `B` times
`exp (-η L(s-2)/2)`. The fields between two steps stay in the chart, and the components partition
the fine sites over `A`.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.ClusterIncrement SigmaModel.HistoryMatchedIncrement

namespace BlockIncrement

/-- The neighbourhood of radius zero is the set itself. -/
private theorem nbhd_zero {R : ℕ} [NeZero R] (A : Finset (Site R R)) :
    neighbourhood A 0 = A := by
  ext x
  rw [mem_nbhd]
  constructor
  · rintro ⟨y, hy, hd⟩
    exact (Bg.PathGeometry.dist_zero_iff _ _).mp (Nat.le_zero.mp hd) ▸ hy
  · intro hx
    exact ⟨x, hx, ((Bg.PathGeometry.dist_zero_iff _ _).mpr rfl).le⟩

/-- A match of the blocks about `A`, a lift of it to the fine sites, and two fields on each grid
which agree at lifted sites and change only over `A`. -/
private structure Lifted {n : ℕ} {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m) (τ : ℝ)
    (q₀ q₁ : Config g.X n) (v₀ v₁ : Config g'.X n) : Prop where
  chart₀ : q₀ ∈ chart τ
  chart₁ : q₁ ∈ chart τ
  chart₀' : v₀ ∈ chart τ
  chart₁' : v₁ ∈ chart τ
  off : ∀ x, g.index x ∉ A → q₀ x = q₁ x
  off' : ∀ x, g'.index x ∉ A' → v₀ x = v₁ x
  lift₀ : ∀ x : {x : g.X // g.index x ∈ neighbourhood A s}, q₀ x.val = v₀ (P.fine x).val
  lift₁ : ∀ x : {x : g.X // g.index x ∈ neighbourhood A s}, q₁ x.val = v₁ (P.fine x).val

/-- The change of one connected set of blocks changes the two energies by almost the same
amount. -/
private theorem component (hfine : BlockFineMatch.Stmt) {n : ℕ}
    {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L) {τ C η : ℝ} {s₀ : ℕ}
    {same : Bool} {U : Config g.X n → ℝ} {U' : Config g'.X n → ℝ}
    (hinc : IncrementMatch same τ C η s₀ U U') {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    (m : Match A A' s) (hm : m.sameGrid = same) (hs : 4 ≤ s) (hs₀ : s₀ ≤ g.L*(s-2)/2)
    (hsame : same = true → g.fine = g'.fine)
    (hcross : same = false → g.fine ≤ g'.fine ∧ g'.remainder = 0)
    (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets)
    {q₀ q₁ : Config g.X n} {v₀ v₁ : Config g'.X n} (h : Lifted P τ q₀ q₁ v₀ v₁)
    (S B : Finset g.Y) (hSA : S ⊆ A)
    (hS : ∀ Y ∈ S, ∀ W ∈ A, siteDist Y W ≤ 1 → W ∈ S)
    (hBne : B.Nonempty) (hBS : B ⊆ S) (hB : BlockConnected B)
    (hrest : ∀ Y ∈ S \ B, ∀ W ∈ A, siteDist Y W ≤ 1 → W ∈ S \ B) :
    |(U (mix g.index S q₀ q₁) - U (mix g.index (S \ B) q₀ q₁)) -
      (U' (mix g'.index (S.image (siteMap m)) v₀ v₁) -
        U' (mix g'.index ((S \ B).image (siteMap m)) v₀ v₁))| ≤
      C * (Finset.univ.filter fun x : g.X => g.index x ∈ B).card *
        Real.exp (-η * ((g.L*(s-2)/2 : ℕ) : ℝ)) := by
  set F : Finset g.X := Finset.univ.filter fun x => g.index x ∈ B with hFdef
  have hF (x : g.X) : x ∈ F ↔ g.index x ∈ B := by simp [hFdef]
  obtain ⟨F', m', hm', hlift⟩ := hfine g g' hg hg' hL A A' s m hs
    (fun h => hsame (hm ▸ h)) (fun h => hcross (hm ▸ h)) P hP B (hBS.trans hSA) hBne hB
  have h0s : 0 ≤ s := Nat.zero_le s
  have hin {S₀ : Finset g.Y} (h₀ : S₀ ⊆ A) : S₀ ⊆ neighbourhood A s :=
    h₀.trans ((nbhd_zero A).symm.trans_subset (nbhd_mono h0s))
  -- The two mixed fields agree at matched sites.
  have hagree (S₀ : Finset g.Y) (h₀ : S₀ ⊆ A) :
      m'.agree (mix g.index S₀ q₀ q₁) (mix g'.index (S₀.image (siteMap m)) v₀ v₁) := by
    intro x
    obtain ⟨hx, he⟩ := hlift x
    have hidx : g'.index (P.fine ⟨x.val, hx⟩).val = siteMap m (g.index x.val) := by
      rw [P.fine_block, siteMap_coe m ⟨g.index x.val, hx⟩]
    have hiff : siteMap m (g.index x.val) ∈ S₀.image (siteMap m) ↔ g.index x.val ∈ S₀ := by
      refine ⟨fun hmem => ?_, Finset.mem_image_of_mem _⟩
      obtain ⟨Z, hZ, hZe⟩ := Finset.mem_image.mp hmem
      exact siteMap_injOn m (hin h₀ hZ) hx hZe ▸ hZ
    unfold mix
    simp only [he, hidx, hiff]
    split_ifs
    · exact h.lift₁ ⟨x.val, hx⟩
    · exact h.lift₀ ⟨x.val, hx⟩
  -- The fine sites over the matched blocks belong to the matched set.
  have hmemF' (y : g'.X) (hy : g'.index y ∈ B.image (siteMap m)) : y ∈ F' := by
    obtain ⟨Z, hZ, hZe⟩ := Finset.mem_image.mp hy
    have hZ0 : Z ∈ neighbourhood A 0 := (nbhd_zero A).symm ▸ hSA (hBS hZ)
    have hys : g'.index y ∈ neighbourhood A' s := by
      refine nbhd_mono h0s ?_
      rw [← hZe, ← image_nbhd m h0s]
      exact Finset.mem_image_of_mem _ hZ0
    set x := P.fine.symm ⟨y, hys⟩ with hxdef
    have hPx : P.fine x = ⟨y, hys⟩ := P.fine.apply_symm_apply _
    have hxZ : g.index x.val = Z := by
      refine siteMap_injOn m x.property (nbhd_mono h0s hZ0) ?_
      rw [hZe, siteMap_coe m ⟨g.index x.val, x.property⟩, ← P.fine_block, hPx]
    have hxF : x.val ∈ F := (hF _).mpr (hxZ ▸ hZ)
    have hx0 : x.val ∈ neighbourhood F (g.L*(s-2)/2) :=
      mem_nbhd.mpr ⟨x.val, hxF, by rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl]; omega⟩
    obtain ⟨hx, he⟩ := hlift ⟨x.val, hx0⟩
    have hc := (m'.changed ⟨x.val, hx0⟩).mp hxF
    rw [he] at hc
    change (P.fine x).val ∈ F' at hc
    rwa [hPx] at hc
  have hchart (S₀ : Finset g.Y) (h₀ : S₀ ⊆ A)
      (hc : ∀ Y ∈ S₀, ∀ W ∈ A, siteDist Y W ≤ 1 → W ∈ S₀) :
      mix g.index S₀ q₀ q₁ ∈ chart τ ∧
        mix g'.index (S₀.image (siteMap m)) v₀ v₁ ∈ chart τ := by
    have himage := closed_image m (r := 0) (by omega) S₀ ((nbhd_zero A).symm ▸ h₀)
      (by rwa [nbhd_zero])
    rw [nbhd_zero] at himage
    exact ⟨mix_mem_chart hg h.chart₀ h.chart₁ _ _ hc fun x hx => (h.off x hx).symm,
      mix_mem_chart hg' h.chart₀' h.chart₁' _ _ himage fun x hx => (h.off' x hx).symm⟩
  have hdiff : S \ B ⊆ A := Finset.sdiff_subset.trans hSA
  exact hinc F F' (g.L*(s-2)/2) hs₀ m' (hm'.trans hm) _ _ _ _
    (hchart _ hdiff hrest).1 (hchart S hSA hS).1 (hchart _ hdiff hrest).2 (hchart S hSA hS).2
    (fun x hx => by
      have hxB : g.index x ∉ B := fun hmem => hx ((hF x).mpr hmem)
      simp [mix, Finset.mem_sdiff, hxB])
    (fun y hy => by
      have hiff : g'.index y ∈ (S \ B).image (siteMap m) ↔ g'.index y ∈ S.image (siteMap m) := by
        refine ⟨fun hmem => Finset.image_subset_image Finset.sdiff_subset hmem, fun hmem => ?_⟩
        obtain ⟨Z, hZ, hZe⟩ := Finset.mem_image.mp hmem
        refine Finset.mem_image.mpr ⟨Z, Finset.mem_sdiff.mpr ⟨hZ, fun hZB => hy ?_⟩, hZe⟩
        exact hmemF' y (Finset.mem_image.mpr ⟨Z, hZB, hZe⟩)
      simp only [mix, hiff])
    (hagree _ hdiff) (hagree S hSA)

end BlockIncrement

/-- P2:L2452–2457, from the match of the fine sites about connected sets of changed blocks. -/
theorem BlockIncrement.proof_of (h₁ : BlockFineMatch.Stmt) : BlockIncrement.Stmt := by
  intro n g g' hg hg' hL τ C η s₀ same U U' _ _ _ hinc A A' s m hm hs hs₀ hsame hcross P hP
    q₀ q₁ v₀ v₁ c₀ c₁ c₀' c₁' off off' lift₀ lift₁
  have h : BlockIncrement.Lifted P τ q₀ q₁ v₀ v₁ :=
    ⟨c₀, c₁, c₀', c₁', off, off', lift₀, lift₁⟩
  set e := Real.exp (-η * ((g.L*(s-2)/2 : ℕ) : ℝ))
  let V (S : Finset g.Y) : Config g.X n := mix g.index S q₀ q₁
  let V' (S : Finset g.Y) : Config g'.X n := mix g'.index (S.image (siteMap m)) v₀ v₁
  let k (S : Finset g.Y) : ℕ := (Finset.univ.filter fun x : g.X => g.index x ∈ S).card
  have main (S : Finset g.Y) : S ⊆ A → (∀ Y ∈ S, ∀ W ∈ A, siteDist Y W ≤ 1 → W ∈ S) →
      |(U (V S) - U q₀) - (U' (V' S) - U' v₀)| ≤ C * k S * e := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSA hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · have e₁ : V ∅ = q₀ := funext fun x => by simp [V, mix]
        have e₂ : V' ∅ = v₀ := funext fun x => by simp [V', mix]
        simp [e₁, e₂, k]
      obtain ⟨B, hBne, hBS, hB, hrest⟩ := split_component _ S hne hS
      have i₁ := ih _ (Finset.sdiff_ssubset hBS hBne) (Finset.sdiff_subset.trans hSA) hrest
      have i₂ : |(U (V S) - U (V (S \ B))) - (U' (V' S) - U' (V' (S \ B)))| ≤ C * k B * e :=
        BlockIncrement.component h₁ hg hg' hL hinc m hm hs hs₀ hsame hcross P hP h
          S B hSA hS hBne hBS hB hrest
      have hk : k S = k (S \ B) + k B := by
        dsimp only [k]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          have := @hBS (g.index x)
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff]
          tauto
        · refine Finset.disjoint_filter.mpr fun x _ hx => ?_
          exact (Finset.mem_sdiff.mp hx).2
      calc |(U (V S) - U q₀) - (U' (V' S) - U' v₀)|
          = |((U (V (S \ B)) - U q₀) - (U' (V' (S \ B)) - U' v₀)) +
              ((U (V S) - U (V (S \ B))) - (U' (V' S) - U' (V' (S \ B))))| := by
            congr 1
            ring
        _ ≤ C * k (S \ B) * e + C * k B * e := (abs_add_le _ _).trans (add_le_add i₁ i₂)
        _ = C * k S * e := by
          rw [hk, Nat.cast_add]
          ring
  have hA := main A subset_rfl fun _ _ W hW _ => hW
  have e₁ : V A = q₁ := funext fun x => by
    by_cases hx : g.index x ∈ A
    · simp [V, mix, hx]
    · simp [V, mix, hx, off x hx]
  have himage : A.image (siteMap m) = A' := by
    have := image_nbhd m (Nat.zero_le s)
    rwa [BlockIncrement.nbhd_zero, BlockIncrement.nbhd_zero] at this
  have e₂ : V' A = v₁ := funext fun x => by
    dsimp only [V']
    rw [himage]
    by_cases hx : g'.index x ∈ A'
    · simp [mix, hx]
    · simp [mix, hx, off' x hx]
  rwa [e₁, e₂] at hA

end SigmaModel
