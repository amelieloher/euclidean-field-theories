module

public import SigmaModel.Proofs.Exp.LocalTerms.Supports

/-! # SingleLabels (L1563–L1578, L1590).
Each single label occupies a pair of neighbouring blocks or one block. A bounded
multiple of the load unit covers its enlarged support.
-/

public section

namespace SigmaModel.ExpLocalTerms

open scoped Classical
open ObsLoads

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private def basePair : StepLabel G G' → G' × G'
  | .fineMark e _ | .prof (.inl e) =>
      (X.T.blockOf X.g X.T' e.1, X.T.blockOf X.g X.T' (X.T.tip e))
  | .outMark f => (f.1, X.T'.tip f)
  | .blockMark y | .chart y | .prof (.inr y) => (y, y)
  | _ => (0, 0)

private theorem single_place (l : StepLabel G G') (hl : l.IsSingle) :
    X.place l = {(basePair X l).1, (basePair X l).2} := by
  cases l with
  | prof a => cases a <;> simp [basePair, StepOn.place]
  | old | term => simp [StepLabel.IsSingle] at hl
  | _ => simp [basePair, StepOn.place]

private theorem base_dist (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (l : StepLabel G G') :
    X.T'.graphDist (basePair X l).1 (basePair X l).2 ≤ 1 := by
  cases l with
  | fineMark e _ => exact parent_tip_dist hg hc e
  | outMark f => exact tip_dist X.T' f
  | prof a => cases a with
    | inl e => exact parent_tip_dist hg hc e
    | inr y => simp [basePair, graphDist_self]
  | _ => simp [basePair, graphDist_self]

private theorem single_near (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM' : 1 ≤ X.M') (hMM' : X.M ≤ 2 * X.M') (l : StepLabel G G') (hl : l.IsSingle)
    {y : G'} (hy : y ∈ X.supp l) :
    X.T'.graphDist (basePair X l).1 y ≤ 207 * X.M' := by
  unfold StepOn.supp at hy
  rw [single_place X l hl] at hy
  let a : ℝ := if l.IsMark then 50 else 20
  have ha : 0 ≤ a := by dsimp [a]; split <;> norm_num
  have ha' : a ≤ 50 := by dsimp [a]; split <;> norm_num
  obtain ⟨x, hx, hxy⟩ := wide_near hg hM' hMM' ha ha' hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · omega
  · have h := graphDist_triangle X.T' (basePair X l).1 (basePair X l).2 y
    have h' := base_dist X hg hc l
    omega

private theorem single_geometry (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM' : 1 ≤ X.M') (hMM' : X.M ≤ 2 * X.M') (l : StepLabel G G') (hl : l.IsSingle) :
    X.T'.Connected (X.supp l) ∧
      X.T'.load X.M' (X.supp l) ≤ meshCost 207 + 207 + 1 := by
  constructor
  · unfold StepOn.supp
    rw [single_place X l hl]
    apply connected_wide_pair _ _ (base_dist X hg hc l) X.M
    split <;> norm_num
  · exact load_le_of_centres X.T' 207 X.M' hM' _ (fun _ => (basePair X l).1) 0
      (fun _ => by simp [graphDist_self])
      (fun y hy => ⟨0, le_rfl, single_near X hg hc hM' hMM' l hl hy⟩) |>.trans (by simp)

private theorem single_count (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM' : 1 ≤ X.M') (hMM' : X.M ≤ 2 * X.M') (y : G')
    (Y : Finset (StepLabel G G')) (hY : ∀ l ∈ Y, l.IsSingle ∧ y ∈ X.supp l) :
    Y.card ≤ (6 * X.g.block.card + 5) * (2 * (207 * X.M') + 1) ^ 2 := by
  let B := graphBox X.T' y (207 * X.M')
  let A := sitesOf X.g X.T X.T' B
  let E := A ×ˢ (Finset.univ : Finset (Fin 2))
  let F := B ×ˢ (Finset.univ : Finset (Fin 2))
  let U₁ := E.image (fun e => (StepLabel.fineMark e true : StepLabel G G'))
  let U₂ := E.image (fun e => (StepLabel.fineMark e false : StepLabel G G'))
  let U₃ := E.image (fun e => (StepLabel.prof (.inl e) : StepLabel G G'))
  let U₄ := F.image (fun e => (StepLabel.outMark e : StepLabel G G'))
  let U₅ := B.image (fun x => (StepLabel.blockMark x : StepLabel G G'))
  let U₆ := B.image (fun x => (StepLabel.prof (.inr x) : StepLabel G G'))
  let U₇ := B.image (fun x => (StepLabel.chart x : StepLabel G G'))
  let U := U₁ ∪ U₂ ∪ U₃ ∪ U₄ ∪ U₅ ∪ U₆ ∪ U₇
  have hsub : Y ⊆ U := by
    intro l hl
    obtain ⟨hs, hy⟩ := hY l hl
    have hb : (basePair X l).1 ∈ B :=
      mem_graphBox X.T' (by rw [graphDist_symm]; exact single_near X hg hc hM' hMM' l hs hy)
    have hE (e : EdgeOf G) (he : X.T.blockOf X.g X.T' e.1 ∈ B) : e ∈ E :=
      Finset.mem_product.mpr ⟨fine_mem_sitesOf hg hc he, Finset.mem_univ _⟩
    have hF (e : EdgeOf G') (he : e.1 ∈ B) : e ∈ F :=
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩
    dsimp [U]
    cases l with
    | fineMark e b =>
      have he := hE e hb
      cases b
      · simp [U₂, Finset.mem_image_of_mem _ he]
      · simp [U₁, Finset.mem_image_of_mem _ he]
    | blockMark x =>
      change x ∈ B at hb
      simp [U₅, hb]
    | outMark e => simp [U₄, Finset.mem_image_of_mem _ (hF e hb)]
    | chart x =>
      change x ∈ B at hb
      simp [U₇, hb]
    | prof a => cases a with
      | inl e => simp [U₃, Finset.mem_image_of_mem _ (hE e hb)]
      | inr x =>
        change x ∈ B at hb
        simp [U₆, hb]
    | old | term => simp [StepLabel.IsSingle] at hs
  have hcard : U.card ≤ 3 * E.card + F.card + 3 * B.card := by
    have h₁ : U₁.card ≤ E.card := Finset.card_image_le
    have h₂ : U₂.card ≤ E.card := Finset.card_image_le
    have h₃ : U₃.card ≤ E.card := Finset.card_image_le
    have h₄ : U₄.card ≤ F.card := Finset.card_image_le
    have h₅ : U₅.card ≤ B.card := Finset.card_image_le
    have h₆ : U₆.card ≤ B.card := Finset.card_image_le
    have h₇ : U₇.card ≤ B.card := Finset.card_image_le
    dsimp only [U]
    have h12 := Finset.card_union_le U₁ U₂
    have h123 := Finset.card_union_le (U₁ ∪ U₂) U₃
    have h1234 := Finset.card_union_le (U₁ ∪ U₂ ∪ U₃) U₄
    have h12345 := Finset.card_union_le (U₁ ∪ U₂ ∪ U₃ ∪ U₄) U₅
    have h123456 := Finset.card_union_le (U₁ ∪ U₂ ∪ U₃ ∪ U₄ ∪ U₅) U₆
    have h1234567 := Finset.card_union_le (U₁ ∪ U₂ ∪ U₃ ∪ U₄ ∪ U₅ ∪ U₆) U₇
    omega
  have hE : E.card = 2 * A.card := by simp [E, mul_comm]
  have hF : F.card = 2 * B.card := by simp [F, mul_comm]
  have hA : A.card ≤ B.card * X.g.block.card := sitesOf_card _
  refine (Finset.card_le_card hsub).trans (hcard.trans ?_)
  rw [hE, hF]
  calc
    _ ≤ 3 * (2 * (B.card * X.g.block.card)) + 2 * B.card + 3 * B.card := by gcongr
    _ = (6 * X.g.block.card + 5) * B.card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (graphBox_card X.T' y _)

end SigmaModel.ExpLocalTerms

namespace SigmaModel

open ExpLocalTerms ObsLoads

theorem SingleLabels.proof_of (hLarge : LargeStep.Stmt) : SingleLabels.Stmt := by
  intro n Cl hn _
  obtain ⟨P₀, hlarge⟩ := hLarge n 0 Cl hn
  refine ⟨2, 2, P₀, fun L hL σ a => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun Kc _ => ?_⟩⟩⟩
  let D : ℕ := max (ObsEnergy.blockBox L).card (ObsEnergy.blockBox (5 * L)).card
  let K : ℝ := max (meshCost 207 + 207 + 1 : ℕ) ((6 * D + 5 : ℕ) * 415 ^ 2)
  have hK : 1 ≤ K := by
    have h : (1 : ℝ) ≤ (meshCost 207 + 207 + 1 : ℕ) := by
      exact_mod_cast (show 1 ≤ meshCost 207 + 207 + 1 by omega)
    exact h.trans (le_max_left _ _)
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, hH⟩ := hlarge P hP L hL K hK
  refine ⟨H₀, fun H hH' k hk X₀ hX₀ => ?_⟩
  have hs := hH H hH' σ a W Kc k hk X₀ hX₀
  obtain ⟨ε, b, c, _, hreg, _⟩ := hX₀.kernels
  intro 𝕜 _ G G' _ _ X r δ κ he hR
  have hg : X.g.IsLawful := he.symm ▸ hreg.grid.lawful
  have hside : X.g.side = L ∨ X.g.side = 5 * L := he.symm ▸ hX₀.side
  have hD : X.g.block.card ≤ D := by
    have hh := ObsEnergy.block_card_le hg
    rw [Fintype.card_coe] at hh
    rcases hside with h | h <;> rw [h] at hh
    · exact hh.trans (le_max_left _ _)
    · exact hh.trans (le_max_right _ _)
  have hM' : 1 ≤ X.M' := by exact_mod_cast (show (1 : ℝ) ≤ X.M' from
    he.symm ▸ hK.trans hs.range.2)
  have hMM' : X.M ≤ 2 * X.M' := by exact_mod_cast (show (X.M : ℝ) ≤ 2 * X.M' from
    he.symm ▸ hs.ratioM.2)
  have hM'M : X.M' ≤ X.M := he.symm ▸ hs.ratioM.1
  have hp' : 1 ≤ X.p := he.symm ▸ hs.one_le_p
  have hb : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
  refine ⟨fun l hl => ?_, fun y Y hY => ?_⟩
  · obtain ⟨hconn, hload⟩ := single_geometry X hg hR.coarse hM' hMM' l hl
    exact ⟨hconn, (Nat.cast_le.mpr hload).trans (le_max_left _ _)⟩
  · have hh := single_count X hg hR.coarse hM' hMM' y Y hY
    have hM : (2 * (207 * X.M') + 1 : ℕ) ≤ 415 * X.M := by omega
    calc
      (Y.card : ℝ) ≤ ((6 * X.g.block.card + 5 : ℕ) : ℝ) *
          ((2 * (207 * X.M') + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hh
      _ ≤ ((6 * D + 5 : ℕ) : ℝ) * (415 * X.big) ^ 2 := by
        gcongr
        exact (Nat.cast_le.mpr hM).trans (by push_cast; gcongr)
      _ = ((6 * D + 5 : ℕ) : ℝ) * 415 ^ 2 * X.big ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end SigmaModel
