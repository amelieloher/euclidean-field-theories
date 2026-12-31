module

public import SigmaModel.Proofs.Count.RawKept.Frame
public import SigmaModel.Proofs.Count.RawKept.GeometryFrame
public import SigmaModel.Proofs.Count.RawKept.PlanePatterns

/-! Uniform retained selection comparisons before forming tuples and joined covers,
L7073–L7092. -/

public section

namespace SigmaModel.CountRawKept

open Finset Bg.Polymer
open scoped Classical

/-- One reference list size works at every anchor, with a uniform tolerance for all valid
selections in the retained support. -/
@[expose] def RetainedPatterns {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X Y : StepOn ℂ n G G') (M A N : ℕ) (τ : ℝ) : Prop :=
  ∀ o : G', ∃ ls : Finset (StepLabel G G'), ls.card ≤ N ∧
    ∀ P, o ∈ P → X.T'.load M P ≤ A →
      (∀ C, X.ValidSel C → X.selections.support C ⊆ P → C ⊆ ls) ∧
      ∀ C, X.ValidSel C → X.selections.support C ⊆ P →
        ((∀ l ∈ C, l.outs = ∅) → ∀ o' ∈ X.selections.support C,
          X.T'.JetLe 7 X.u' o' (X.selections.graph X.T' C)
            (fun q => X.selections.weight C q - Y.selections.weight C q) τ) ∧
        ∀ q, ‖X.selections.weight C q - Y.selections.weight C q‖ ≤ τ

/-- From the finite reference list and translation comparison, obtain the same bound at every
anchor of the plane. -/
theorem retainedPatterns_plane {n : ℕ} {X Y : StepOn ℂ n Lattice Lattice}
    (hX : PlaneTranslation X) (hY : PlaneTranslation Y)
    (hXp : X.T' = Periods.plane) (hg : X.g = Y.g)
    (hsame : Y.selections = {X.selections with weight := Y.selections.weight})
    (M A : ℕ) (hM : 1 ≤ M) (ls₀ : Finset (StepLabel Lattice Lattice))
    (hls : ∀ C, X.ValidSel C → X.selections.support C ⊆
      (finite_graphBall Periods.plane 0 (3 * (M * A))).toFinset → C ⊆ ls₀)
    (τ : ℝ)
    (hnear : ∀ C ⊆ ls₀, X.ValidSel C →
      ((∀ l ∈ C, l.outs = ∅) → ∀ o ∈ X.selections.support C,
        X.T'.JetLe 7 X.u' o (X.selections.graph X.T' C)
          (fun q => X.selections.weight C q - Y.selections.weight C q) τ) ∧
      ∀ q, ‖X.selections.weight C q - Y.selections.weight C q‖ ≤ τ) :
    RetainedPatterns X Y M A ls₀.card τ := by
  let R := 3 * (M * A)
  let B₀ := (finite_graphBall Periods.plane 0 R).toFinset
  intro o
  let ls := ls₀.image (shiftLabel X.g o)
  refine ⟨ls, Finset.card_image_le, ?_⟩
  intro P ho hl
  have hPB : P ⊆ B₀.image (· + o) := by
    intro x hx
    have hd := (LocSiteSums.graphDist_le_of_load X.T'
      (ObsLoads.load_eligible (T := X.T') hM P).1 rfl ho hx).trans
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left M hl))
    rw [hXp] at hd
    refine mem_image.mpr ⟨x - o, ?_, sub_add_cancel _ _⟩
    simp only [B₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    simpa [Periods.graphDist] using hd
  refine ⟨fun C hC hsub => hX.labels B₀ ls₀ hls o C hC (hsub.trans hPB), ?_⟩
  intro C hC hsub
  let C₀ := C.image (shiftLabel X.g (-o))
  have hC₀ := (hX.valid C (-o)).2 hC
  have heq : C₀.image (shiftLabel X.g o) = C := by
    rw [show C₀ = C.image (shiftLabel X.g (-o)) from rfl, Finset.image_image]
    have hh : shiftLabel X.g o ∘ shiftLabel X.g (-o) = id := by
      funext l; simpa using shiftLabel_inv X.g (-o) l
    rw [hh, Finset.image_id]
  have hCB : X.selections.support C₀ ⊆ B₀ := by
    intro x hx
    have hx' : x + o ∈ X.selections.support C := by
      rw [← heq, hX.support hC₀ o]
      exact mem_image_of_mem _ hx
    obtain ⟨y, hy, he⟩ := mem_image.mp (hPB (hsub hx'))
    rwa [add_right_cancel he] at hy
  obtain ⟨hj, hv⟩ := hnear C₀ (hls C₀ hC₀ hCB) hC₀
  have hC₀' : Y.ValidSel C₀ := by
    change Y.selections.valid C₀
    rw [hsame]
    exact hC₀
  have ht := plane_selection_near hX hY hg C₀ o hC₀ hC₀' τ hj hv
  dsimp only at ht
  rwa [heq] at ht

/-- Every valid selection fitting the reference region has its labels in the finite set
of valid labels. -/
theorem labels_of_selection {n : ℕ} {X Z : StepOn ℂ n Lattice Lattice}
    (hT : X.T = Z.T) (hshape : X.supp = Z.supp) (B : Finset Lattice)
    (hg : Z.g.IsLawful) (hc : Z.T.IsCoarse Z.g Z.T') :
    let ls := (finite_valid_labels Z hg hc B).toFinset
    ∀ C, X.ValidSel C → X.selections.support C ⊆ B → C ⊆ ls := by
  intro ls C hC hCB l hl
  apply (finite_valid_labels Z hg hc B).mem_toFinset.mpr
  refine ⟨?_, ?_⟩
  · rw [← hshape]
    intro x hx
    apply hCB
    simp only [Selections.support, supportUnion, StepOn.selections, mem_biUnion]
    exact ⟨l, hl, hx⟩
  · intro P J he
    subst l
    rw [← hT]
    exact (hC.old P J hl).2

/-- Finite reference lists followed by a single level threshold for all retained patterns. -/
theorem pattern_frame (hw : WeightContinuity.Stmt) (ht : WeightTranslation.Stmt) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P D W K C₀ =>
      CountDepthDomain n φ L H C₀ fun j U U' w _ =>
        ∀ A : ℕ, ∃ Np Nt : ℕ, ∀ τ : ℝ, 0 < τ →
        ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < i →
          let s : StepScales n := ⟨L, H, P, D, i + j⟩
          ∀ b : ℝ, s.InRange i b → ∀ a : CountRemainder n _,
            a.Admitted U turnCodes s i 8 64 2 w →
            let X := T.stepData Cl s i b W K
            let Y := V.stepData Cl s i b W K
            RetainedPatterns (X.onPlane a.bulk) (Y.onPlane a.bulk) (s.M (i + 1)) A Np τ ∧
            RetainedPatterns (X.onTorus U U' a.smooth a.cover)
              (Y.onTorus U U' a.smooth a.cover) (s.M (i + 1)) A Nt τ := by
  apply CountContinuityFrame.map
    (CountContinuityFrame.and geometry_frame
      (CountContinuityFrame.and (selection_frame hw) (translation_frame ht)))
  intro n e v hf T V Cl φ L H P D W K C hTs hVs hAll
  obtain ⟨⟨hn, hL₂, hH, hg⟩, hSel, hTr⟩ := hAll
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' A
  have hsel := hSel j hj G G' U U' w w' hc hl hl' hww hm hm'
  have htr := hTr j hj G G' U U' w w' hc hl hl' hww hm hm'
  let M := stepM n L H (j - 1)
  have hM : 1 ≤ M := stepM_positive hn hL₂ hH _
  let R := 3 * (M * A)
  let B₀ := (finite_graphBall Periods.plane 0 R).toFinset
  let Z : StepOn ℂ n Lattice Lattice :=
    (T.stepData Cl (⟨L, H, P, D, 1 + j⟩ : StepScales n) 1 1 W K).onPlane ⟨0, 0, 0⟩
  have hZg : Z.g = ordinaryGrid φ L := (hg 1 (by norm_num)).1
  have hZl : Z.g.IsLawful := by rw [hZg]; exact ordinaryGrid_isLawful φ (by omega)
  have hzCoarse : Z.T.IsCoarse Z.g Z.T' := Periods.plane_isCoarse Z.g
  have hfin := finite_valid_labels Z hZl hzCoarse B₀
  let ls₀ := hfin.toFinset
  let ls₁ : Finset (StepLabel G G') := univ
  refine ⟨ls₀.card, ls₁.card, ?_⟩
  intro τ hτ
  have hfinite := finite_threshold (ls₀.powerset ×ˢ ls₁.powerset)
    (fun i c => 0 < i →
      let s : StepScales n := ⟨L, H, P, D, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ a : CountRemainder n G,
        a.Admitted U turnCodes s i 8 64 2 w →
        let X := T.stepData Cl s i b W K
        let Y := V.stepData Cl s i b W K
        let Xp := X.onPlane a.bulk
        let Yp := Y.onPlane a.bulk
        let Xt := X.onTorus U U' a.smooth a.cover
        let Yt := Y.onTorus U U' a.smooth a.cover
        (Xp.ValidSel c.1 → ((∀ l ∈ c.1, l.outs = ∅) →
          ∀ o ∈ Bg.Polymer.supportUnion Xp.supp c.1,
            Xp.T'.JetLe 7 Xp.u' o (Xp.selections.graph Xp.T' c.1)
              (fun q => Xp.selections.weight c.1 q - Yp.selections.weight c.1 q) τ) ∧
          ∀ q, ‖Xp.selections.weight c.1 q - Yp.selections.weight c.1 q‖ ≤ τ) ∧
        (Xt.ValidSel c.2 → ((∀ l ∈ c.2, l.outs = ∅) →
          ∀ o ∈ Bg.Polymer.supportUnion Xt.supp c.2,
            Xt.T'.JetLe 7 Xt.u' o (Xt.selections.graph Xt.T' c.2)
              (fun q => Xt.selections.weight c.2 q - Yt.selections.weight c.2 q) τ) ∧
          ∀ q, ‖Xt.selections.weight c.2 q - Yt.selections.weight c.2 q‖ ≤ τ))
    (fun c _ => hsel c.1 c.2 τ hτ)
  obtain ⟨i₀, hi₀⟩ := hfinite
  refine ⟨i₀, ?_⟩
  intro i hi hi' s b hb a ha X Y
  let Xp := X.onPlane a.bulk
  let Yp := Y.onPlane a.bulk
  let Xt := X.onTorus U U' a.smooth a.cover
  let Yt := Y.onTorus U U' a.smooth a.cover
  have htrX := htr i hi' b hb a ha T (.inl rfl)
  have htrY := htr i hi' b hb a ha V (.inr rfl)
  have hgX : X.g = ordinaryGrid φ L := (hg i hi').1
  have hgY : Y.g = ordinaryGrid φ L := (hg i hi').2
  have hgeom : X.g = Y.g := hgX.trans hgY.symm
  have hM' : s.M (i + 1) = M := by
    change stepM n L H (i + j - (i + 1)) = _
    congr 1; omega
  have hshape : Xp.supp = Z.supp := by
    apply support_geometry_eq (X := Xp) (Y := Z) (hgX.trans hZg.symm) _ rfl rfl
    change stepM n L H (i + j - i) = stepM n L H (1 + j - 1)
    congr 1; omega
  change RetainedPatterns Xp Yp (s.M (i + 1)) A ls₀.card τ ∧
    RetainedPatterns Xt Yt (s.M (i + 1)) A ls₁.card τ
  rw [hM']
  refine ⟨?_, ?_⟩
  · apply retainedPatterns_plane htrX htrY rfl hgeom
      (selections_geometry_eq (X := Xp) (Y := Yp) hgeom rfl rfl rfl) M A hM ls₀
      (labels_of_selection (X := Xp) (Z := Z) rfl hshape B₀ hZl hzCoarse) τ
    intro C hC hv
    exact (hi₀ i hi (C, ∅) (mem_product.mpr ⟨mem_powerset.mpr hC,
      mem_powerset.mpr (empty_subset _)⟩) hi' b hb a ha).1 hv
  · intro o
    refine ⟨ls₁, le_rfl, fun P ho hl => ⟨fun C _ _ => subset_univ _, ?_⟩⟩
    intro C hv _
    exact (hi₀ i hi (∅, C) (mem_product.mpr ⟨mem_powerset.mpr (empty_subset _),
      mem_powerset.mpr (subset_univ _)⟩) hi' b hb a ha).2 hv

/-- A background selection has no marked output bond in any contributing label. -/
theorem base_outs_empty {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X : StepOn ℂ n G G'} {C : Finset (StepLabel G G')} (hC : X.selections.IsBase C) :
    ∀ l ∈ C, l.outs = ∅ := by
  intro l hl
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hz : e ∈ X.selections.outsOf C := mem_biUnion.mpr ⟨l, hl, he⟩
  rw [hC.2.2] at hz
  exact notMem_empty e hz

end SigmaModel.CountRawKept
