module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Exp.MarkedValue.Counts
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Mark counts, tested states and the auxiliary draws, L1485 and L1566–L1577. -/

public section

namespace SigmaModel.ExpIntegral

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

theorem support_subset {C : Finset (StepLabel G G')} {l : StepLabel G G'} (hl : l ∈ C) :
    X.supp l ⊆ X.selections.support C :=
  fun _ hy => Finset.mem_biUnion.mpr ⟨l, hl, hy⟩

private theorem mark_support {C : Finset (StepLabel G G')} {k : Mark G G'}
    (hk : k ∈ StepOn.patternOf C) : ∃ l ∈ C, X.supp (StepOn.markLabel k) = X.supp l := by
  obtain ⟨l, hl, hkl⟩ := Finset.mem_biUnion.mp hk
  refine ⟨l, hl, ?_⟩
  cases l with
  | fineMark e b =>
    simp only [StepLabel.marks, Finset.mem_singleton] at hkl
    subst k
    simp [StepOn.markLabel, StepOn.supp, StepOn.place, StepLabel.IsMark]
  | blockMark Y =>
    simp only [StepLabel.marks, Finset.mem_singleton] at hkl
    subst k
    rfl
  | outMark f =>
    simp only [StepLabel.marks, Finset.mem_singleton] at hkl
    subst k
    rfl
  | old | prof | chart | term => simp [StepLabel.marks] at hkl

private theorem output_mark_iff {C : Finset (StepLabel G G')} (f : EdgeOf G') :
    Sum.inr (Sum.inr f) ∈ StepOn.patternOf C ↔ f ∈ X.selections.outsOf C := by
  simp only [StepOn.patternOf, Selections.outsOf, Finset.mem_biUnion, StepOn.selections]
  constructor <;> rintro ⟨l, hl, hm⟩ <;> exact ⟨l, hl, by
    cases l <;> simp_all [StepLabel.marks, StepLabel.outs]⟩

theorem tested_state {C : Finset (StepLabel G G')} {V : Config G' n}
    (hV : X.selections.test X.T' X.u' V C) (hu : 0 < X.u') (q : Config G n) :
    let s : StepState n G G' := ⟨X.selections.support C, StepOn.patternOf C, V, q⟩
    X.IsPlaced s ∧ X.IsGoodAtMarks s ∧
    (∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k))) ∧
    (∀ l ∈ C, X.IsGood s (X.supp l)) := by
  intro s
  have hg := X.goodOutput_of_test hu hV
  refine ⟨?_, ?_, ?_, fun l hl => hg l hl⟩
  · intro k hk
    obtain ⟨l, hl, he⟩ := mark_support X hk
    rw [he]
    exact support_subset X hl
  · intro k hk
    obtain ⟨l, hl, he⟩ := mark_support X hk
    rw [he]
    exact hg l hl
  · intro k hk f hf
    obtain ⟨l, hl, he⟩ := mark_support X hk
    rw [he] at hf
    rw [output_mark_iff X f]
    exact ⟨hV.1 f, hV.2 f (Finset.mem_biUnion.mpr ⟨l, hl, hf⟩)⟩

theorem mark_card {C : Finset (StepLabel G G')} (hC : X.ValidSel C) :
    (StepOn.patternOf C).card = (C.filter StepLabel.IsMark).card := by
  let mark : StepLabel G G' → Mark G G' := fun l =>
    match l with
    | .fineMark e _ => Sum.inl e
    | .blockMark Y => Sum.inr (Sum.inl Y)
    | .outMark f => Sum.inr (Sum.inr f)
    | _ => Sum.inr (Sum.inl 0)
  have he : StepOn.patternOf C = (C.filter StepLabel.IsMark).image mark := by
    ext k
    constructor
    · intro hk
      obtain ⟨l, hl, hkl⟩ := Finset.mem_biUnion.mp hk
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, by
        cases l <;> simp_all [StepLabel.marks, StepLabel.IsMark]⟩, by
        cases l <;> simp_all [StepLabel.marks, mark]⟩
    · intro hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hl, hm⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_biUnion.mpr ⟨l, hl, by
        cases l <;> simp_all [StepLabel.marks, StepLabel.IsMark, mark]⟩
  rw [he]
  apply Finset.card_image_of_injOn
  intro l hl l' hl' hh
  obtain ⟨hl, hm⟩ := Finset.mem_filter.mp hl
  obtain ⟨hl', hm'⟩ := Finset.mem_filter.mp hl'
  cases l <;> cases l' <;> simp_all [StepLabel.IsMark, mark]
  rename_i e b e' b'
  subst e'
  cases b <;> cases b' <;> simp_all
  all_goals exact False.elim (hC.declared e (by aesop))

theorem choice_mem (B : Finset G') (m : Finset (Mark G G'))
    (σ : X.drawn B m → Option X.g.block) (Y : G') (k : Lattice)
    (h : X.choice B m σ Y = some k) : k ∈ X.g.block := by
  unfold StepOn.choice at h
  split at h
  · rename_i hy
    cases hσ : σ ⟨Y, hy⟩ with
    | none => simp [hσ] at h
    | some l =>
      simp [hσ] at h
      exact h ▸ l.property
  · simp at h

theorem block_card_bound (hg : X.g.IsLawful) (L : ℕ)
    (hs : X.g.side = L ∨ X.g.side = 5 * L) :
    X.g.block.card ≤ (20 * L + 1)^2 := by
  have h := ObsEnergy.block_card_le hg
  rw [Fintype.card_coe, ObsEnergy.blockBox, Pi.card_Icc] at h
  have he : (Finset.Icc (-(2*(X.g.side : ℤ))) (2*(X.g.side : ℤ))).card =
      4 * X.g.side + 1 := by rw [Int.card_Icc]; omega
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans ?_
  apply Nat.pow_le_pow_left
  rcases hs with hs | hs <;> omega

theorem drawn_card_le {D : ℝ} (hd : IsSiteDist X.T.dist D) (hD : 0 ≤ D)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : (X.g.side : ℝ) ≤ X.M)
    (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n) :
    ((X.drawn B m).card : ℝ) ≤ D * 24^2 * (X.M : ℝ)^2 * m.card :=
  MarkedValue.block_count (s := ⟨B, m, V, X.parent V⟩) hd hD hg hc hM B (by norm_num)

end SigmaModel.ExpIntegral
