module

public import SigmaModel.Statements.Exp.Bulk
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Step.SmoothSinglesAgreement.Geometry

/-! Uniqueness of the lift of a selection in a fixed small key (L1049–L1055, L1752). -/

public section

open scoped Classical Matrix
namespace SigmaModel.OutputAgreement

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

theorem fine_injective {g : StepGrid} (hg : g.IsLawful)
    {T : Periods G} {U : Periods G'} (hc : T.IsCoarse g U)
    {P : Finset Lattice} (hi : Set.InjOn U.proj (P : Set Lattice)) :
    Set.InjOn T.proj {x | g.index x ∈ P} := by
  intro x hx y hy he
  obtain ⟨z, hz, hxy⟩ := (hc (x - y)).mp (by rw [map_sub, he, sub_self])
  have h : x = y + g.mat *ᵥ z := by rw [← hxy]; abel
  have hi' : g.index x = g.index y := hi hx hy (by
    rw [h, hg.index_add, map_add, hz, add_zero])
  rw [h, hg.index_add] at hi'
  have hz' : z = 0 := by apply add_left_cancel (a := g.index y); simpa using hi'
  simp [h, hz']

private def LabelWithin (g : StepGrid) (P : Finset Lattice) :
    StepLabel Lattice Lattice → Prop
  | .fineMark e _ => g.index e.1 ∈ P
  | .blockMark Y => Y ∈ P
  | .outMark e => e.1 ∈ P
  | .old Q J => (∀ x ∈ Q, g.index x ∈ P) ∧ (∀ e ∈ J, g.index e.1 ∈ P)
  | .prof (.inl e) => g.index e.1 ∈ P
  | .prof (.inr Y) => Y ∈ P
  | .chart Y => Y ∈ P
  | .term _ Y Q _ => Y ∈ P ∧ Q ⊆ P

private theorem within_of_valid (B : StepOn 𝕜 n Lattice Lattice)
    (hp : B.T = Periods.plane ∧ B.T' = Periods.plane)
    {P : Finset Lattice} {C : Finset (StepLabel Lattice Lattice)}
    (hC : B.ValidSel C) (hS : supportUnion B.supp C ⊆ P)
    {l : StepLabel Lattice Lattice} (hl : l ∈ C) : LabelWithin B.g P l := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have hs : B.place l ⊆ P := by
    refine (show B.place l ⊆ B.supp l from ?_).trans (fun x hx =>
      hS (Finset.mem_biUnion.mpr ⟨l, hl, hx⟩))
    unfold StepOn.supp
    apply subset_wide_nonneg
    split_ifs <;> positivity
  cases l with
  | fineMark e a =>
    exact hs (by simp [StepOn.place, hp, Periods.blockOf, Periods.plane])
  | blockMark Y => exact hs (by simp [StepOn.place])
  | outMark e => exact hs (by simp [StepOn.place])
  | old Q J =>
    have hj := hC.old Q J hl
    have hQ : Q.Nonempty := by
      obtain ⟨e, he⟩ := hj.1
      exact ⟨e.1, hj.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))⟩
    have h : ∀ x ∈ Q, B.g.index x ∈ P := fun x hx => hs (by
      simp [StepOn.place, hQ.ne_empty, blocksOf, hp, Periods.blockOf, Periods.plane]
      exact ⟨x, hx, rfl⟩)
    exact ⟨h, fun e he => h e.1 (hj.2
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))⟩
  | prof a =>
    cases a with
    | inl e => exact hs (by simp [StepOn.place, hp, Periods.blockOf, Periods.plane])
    | inr Y => exact hs (by simp [StepOn.place])
  | chart Y => exact hs (by simp [StepOn.place])
  | term κ Y Q r =>
    exact ⟨hs (by simp [StepOn.place]), fun x hx => hs (by simp [StepOn.place, hx])⟩

/-- Equality of finite images under a map injective on the common domain. -/
theorem finset_image_eq {A H : Type} [DecidableEq H] {f : A → H} {S : Set A}
    (hi : Set.InjOn f S) {C D : Finset A} (hc : ∀ x ∈ C, x ∈ S)
    (hd : ∀ x ∈ D, x ∈ S) (h : C.image f = D.image f) : C = D := by
  apply Finset.coe_injective
  exact (hi.image_eq_image_iff hc hd).mp (by exact_mod_cast h)

private theorem label_inj {g : StepGrid} {T : Periods G} {U : Periods G'}
    {P : Finset Lattice} (hi : Set.InjOn U.proj (P : Set Lattice))
    (hf : Set.InjOn T.proj {x | g.index x ∈ P}) :
    Set.InjOn (projLabel T U) {l | LabelWithin g P l} := by
  have hfe : Set.InjOn T.projEdge {e : EdgeOf Lattice | g.index e.1 ∈ P} :=
    fun e he f h' h => Prod.ext (hf he h' (congrArg Prod.fst h))
      (congrArg (fun a : EdgeOf G => a.2) h)
  have hce : Set.InjOn U.projEdge {e : EdgeOf Lattice | e.1 ∈ P} :=
    fun e he f h' h => Prod.ext (hi he h' (congrArg Prod.fst h))
      (congrArg (fun a : EdgeOf G' => a.2) h)
  intro a ha b hb he
  change LabelWithin g P a at ha
  change LabelWithin g P b at hb
  cases a <;> cases b <;> simp only [projLabel, StepLabel.map] at he <;>
    try contradiction
  all_goals simp only [LabelWithin] at ha hb
  case fineMark.fineMark e r f s =>
    cases StepLabel.fineMark.inj he with
    | intro h1 h2 => rw [hfe ha hb h1, h2]
  case blockMark.blockMark Y Z =>
    exact congrArg StepLabel.blockMark (hi ha hb (StepLabel.blockMark.inj he))
  case outMark.outMark e f =>
    exact congrArg StepLabel.outMark (hce ha hb (StepLabel.outMark.inj he))
  case old.old Q J R K =>
    obtain ⟨h1, h2⟩ := StepLabel.old.inj he
    have hQ := finset_image_eq hf ha.1 hb.1 h1
    have hJ := finset_image_eq hfe ha.2 hb.2 h2
    rw [hQ, hJ]
  case prof.prof a b =>
    have h := StepLabel.prof.inj he
    cases a <;> cases b <;> simp only [Sum.map] at h <;> try contradiction
    · exact congrArg (StepLabel.prof ∘ Sum.inl) (hfe ha hb (Sum.inl.inj h))
    · exact congrArg (StepLabel.prof ∘ Sum.inr) (hi ha hb (Sum.inr.inj h))
  case chart.chart Y Z =>
    exact congrArg StepLabel.chart (hi ha hb (StepLabel.chart.inj he))
  case term.term κ Y Q r κ' Z R s =>
    obtain ⟨hκ, hY, hQ, hr⟩ := StepLabel.term.inj he
    rw [hκ, hi ha.1 hb.1 hY, (Finset.image_eq_image_iff_of_injOn hi ha.2 hb.2).mp hQ, hr]

/-- The entire selection is recovered from its projected labels inside a common key. -/
theorem selection_inj (B : StepOn 𝕜 n Lattice Lattice)
    (hp : B.T = Periods.plane ∧ B.T' = Periods.plane)
    {T : Periods G} {U : Periods G'} (hg : B.g.IsLawful) (hc : T.IsCoarse B.g U)
    {P : Finset Lattice} (hi : Set.InjOn U.proj (P : Set Lattice)) :
    Set.InjOn (fun C : Finset (StepLabel Lattice Lattice) => C.image (projLabel T U))
      {C | B.ValidSel C ∧ supportUnion B.supp C ⊆ P} := by
  intro C hC D hD he
  exact finset_image_eq (label_inj hi (fine_injective hg hc hi))
    (fun l hl => within_of_valid B hp hC.1 hC.2 hl)
    (fun l hl => within_of_valid B hp hD.1 hD.2 hl) he

end SigmaModel.OutputAgreement
