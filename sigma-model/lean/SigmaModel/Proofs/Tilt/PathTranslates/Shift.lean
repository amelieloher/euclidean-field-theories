module

public import SigmaModel.Defs.Tilt.BlockPaths
public import SigmaModel.Proofs.Tilt.PathTranslates.Words

/-!
# Translation of a path (P2:L5565–5573, L5703–5711), for `TiltPathTranslates`

A shift is a translation of the sites of every level, and a permutation of the labels of every
step which translates patches and children accordingly. It maps paths to paths.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltPathTranslates

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {lo hi : Fin (s.J+1)}

theorem mem_stepsIn {l : Fin s.J} : l ∈ stepsIn s lo hi ↔ lo ≤ l.castSucc ∧ l.succ ≤ hi := by
  unfold stepsIn; simp

/-- The translation of the coarse blocks of step `l`. -/
def atCoarse (v : (k : Fin (s.J+1)) → s.LevelSite true k) (l : Fin s.J) :
    (s.grid hs true l).Y := v l.succ

/-- The translation of the fine sites of step `l`. -/
def atFine (v : (k : Fin (s.J+1)) → s.LevelSite true k) (l : Fin s.J) :
    (s.grid hs true l).X := v l.castSucc

/-- Translations of the sites and of the labels of a descent between `lo` and `hi`. -/
structure PathShift (D : Chain s hs) (lo hi : Fin (s.J+1)) where
  site : (k : Fin (s.J+1)) → s.LevelSite true k
  label : (l : Fin s.J) → Equiv.Perm (s.grid hs true l).TestLabel
  outside : ∀ k, ¬(lo ≤ k ∧ k ≤ hi) → site k = 0
  patch : ∀ l ∈ stepsIn s lo hi, ∀ j,
    ((D.steps true l).data.rules (label l j)).patch =
      ((D.steps true l).data.rules j).patch.map
        (Equiv.addRight (atCoarse (hs := hs) site l)).toEmbedding
  index : ∀ l ∈ stepsIn s lo hi, ∀ z : (s.grid hs true l).X,
    (s.grid hs true l).index (z + atFine site l) =
      (s.grid hs true l).index z + atCoarse site l

namespace PathShift

variable (S : PathShift D lo hi)

/-- The translate of a path. -/
def apply (γ : BlockPath s hs) : BlockPath s hs :=
  (fun k => γ.1 k + S.site k, fun l => (γ.2 l).map (S.label l).toEmbedding)

/-- The inverse shift. -/
def symm : PathShift D lo hi where
  site k := -S.site k
  label l := (S.label l).symm
  outside k hk := by rw [S.outside k hk, neg_zero]
  patch l hl j := by
    have h := S.patch l hl ((S.label l).symm j)
    rw [Equiv.apply_symm_apply] at h
    change _ = Finset.map (Equiv.addRight (-atCoarse (hs := hs) S.site l)).toEmbedding _
    ext y
    rw [h]
    simp only [Finset.mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight, neg_neg,
      add_neg_cancel_right]
  index l hl z := by
    change (s.grid hs true l).index (z + -atFine S.site l) =
      (s.grid hs true l).index z + -atCoarse S.site l
    have h := S.index l hl (z + -atFine S.site l)
    rw [neg_add_cancel_right] at h
    exact eq_add_neg_of_add_eq h.symm

theorem symm_apply_apply (γ : BlockPath s hs) : S.symm.apply (S.apply γ) = γ := by
  refine Prod.ext (funext fun k => ?_) (funext fun l => ?_)
  · change γ.1 k + S.site k + -S.site k = γ.1 k
    exact add_neg_cancel_right _ _
  · change ((γ.2 l).map (S.label l).toEmbedding).map (S.label l).symm.toEmbedding = γ.2 l
    ext x
    simp [Finset.mem_map_equiv]

theorem apply_symm_apply (γ : BlockPath s hs) : S.apply (S.symm.apply γ) = γ := by
  refine Prod.ext (funext fun k => ?_) (funext fun l => ?_)
  · change γ.1 k + -S.site k + S.site k = γ.1 k
    exact neg_add_cancel_right _ _
  · change ((γ.2 l).map (S.label l).symm.toEmbedding).map (S.label l).toEmbedding = γ.2 l
    ext x
    simp [Finset.mem_map_equiv]

theorem componentPatch_apply {l : Fin s.J} (hl : l ∈ stepsIn s lo hi)
    (A : Finset (s.grid hs true l).TestLabel) :
    letI := (D.steps true l).order
    componentPatch (D.steps true l).data (A.map (S.label l).toEmbedding) =
      (componentPatch (D.steps true l).data A).map
        (Equiv.addRight (atCoarse (hs := hs) S.site l)).toEmbedding := by
  let := (D.steps true l).order
  unfold componentPatch
  rw [neighbourhood_relabel _ _ _ (S.patch l hl)]
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hy⟩
    change y ∈ ((D.steps true l).data.rules (S.label l a)).patch at hy
    rw [S.patch l hl] at hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨z, ⟨a, ha, hz⟩, rfl⟩
  · rintro ⟨z, ⟨a, ha, hz⟩, rfl⟩
    refine ⟨S.label l a, ⟨a, ha, rfl⟩, ?_⟩
    rw [S.patch l hl]
    exact Finset.mem_map_of_mem _ hz

theorem mem_componentChildren_apply {l : Fin s.J} (hl : l ∈ stepsIn s lo hi)
    {A : Finset (s.grid hs true l).TestLabel} {z : (s.grid hs true l).X} :
    letI := (D.steps true l).order
    z ∈ componentChildren (D.steps true l).data A →
      z + atFine S.site l ∈
        componentChildren (D.steps true l).data (A.map (S.label l).toEmbedding) := by
  let := (D.steps true l).order
  intro hz
  unfold componentChildren at hz ⊢
  rw [Finset.mem_filter] at hz ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [S.index l hl, S.componentPatch_apply hl]
  exact Finset.mem_map_of_mem _ hz.2

theorem mem_connectedTouching_apply {l : Fin s.J} (hl : l ∈ stepsIn s lo hi)
    {A : Finset (s.grid hs true l).TestLabel} {y : (s.grid hs true l).Y} :
    letI := (D.steps true l).order
    A ∈ connectedTouching (D.steps true l).data y →
      A.map (S.label l).toEmbedding ∈
        connectedTouching (D.steps true l).data (y + atCoarse S.site l) := by
  let := (D.steps true l).order
  intro hA
  classical
  unfold connectedTouching at hA ⊢
  rw [Finset.mem_filter] at hA ⊢
  obtain ⟨-, hc, j, hj, hy⟩ := hA
  refine ⟨Finset.mem_univ _, connected_relabel _ _ _ (S.patch l hl) hc,
    S.label l j, Finset.mem_map_of_mem (S.label l).toEmbedding hj, ?_⟩
  rw [S.patch l hl]
  exact Finset.mem_map_of_mem _ hy

theorem isPath_apply {m : ℕ} {γ : BlockPath s hs} (h : IsPath D lo hi m γ) :
    IsPath D lo hi m (S.apply γ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun k hk => ?_⟩
  · let := (D.steps true l).order
    rcases h1 l hl with ⟨he, hi⟩ | ⟨hA, hm, hz⟩
    · refine Or.inl ⟨?_, ?_⟩
      · change (γ.2 l).map (S.label l).toEmbedding = ∅
        rw [he, Finset.map_empty]
      · exact (S.index l hl _).trans (congrArg (· + atCoarse (hs := hs) S.site l) hi)
    · exact Or.inr ⟨S.mem_connectedTouching_apply hl hA, (Finset.card_map _).trans_le hm,
        S.mem_componentChildren_apply hl hz⟩
  · change (γ.2 l).map (S.label l).toEmbedding = ∅
    rw [h2 l hl, Finset.map_empty]
  · change γ.1 k + S.site k = 0
    rw [h3 k hk, S.outside k hk, add_zero]

/-- The shift maps the paths from one block onto the paths from the translated block. -/
theorem bijOn_pathsFrom {m : ℕ} {y y' : s.LevelSite true hi} (hy : y + S.site hi = y') :
    Set.BijOn S.apply (pathsFrom D lo hi m y) (pathsFrom D lo hi m y') := by
  have mem : ∀ {w : s.LevelSite true hi} {γ : BlockPath s hs},
      γ ∈ (pathsFrom D lo hi m w : Set (BlockPath s hs)) ↔
        IsPath D lo hi m γ ∧ γ.1 hi = w := by
    intro w γ; simp [pathsFrom]
  refine Set.InvOn.bijOn (f' := S.symm.apply)
    ⟨fun γ _ => S.symm_apply_apply γ, fun γ _ => S.apply_symm_apply γ⟩
    (fun γ hγ => ?_) (fun γ hγ => ?_)
  · obtain ⟨h, he⟩ := mem.mp hγ
    exact mem.mpr ⟨S.isPath_apply h, (congrArg (· + S.site hi) he).trans hy⟩
  · obtain ⟨h, he⟩ := mem.mp hγ
    refine mem.mpr ⟨S.symm.isPath_apply h, ?_⟩
    refine (congrArg (· + -S.site hi) (he.trans hy.symm)).trans ?_
    exact add_neg_cancel_right _ _

end PathShift

end

end SigmaModel.TiltPathTranslates
