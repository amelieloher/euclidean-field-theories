module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-! The physical and chart read sets of SelectionIntegralBase, L1487–L1491 and L1666. -/

public section

namespace SigmaModel.IntegralBase

open Classical in
/-- These labels carry the second chart cutoff. -/
@[expose] def hasAttachment {G G' : Type} : StepLabel G G' → Prop
  | .old _ _ | .prof _ | .term _ _ _ _ => True
  | _ => False

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

open Classical in
/-- The free sites in the attachment cutoff. -/
@[expose] noncomputable def attachmentSites (B : Finset G') (m : Finset (Mark G G'))
    (P : Finset G') :
    Finset G :=
  (X.free B m).filter fun x => X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P

open Classical in
/-- The free sites in the compulsory second cutoff. -/
@[expose] noncomputable def markSites (B : Finset G') (m : Finset (Mark G G')) : Finset G :=
  (X.free B m).filter fun x => X.Near m 20 (X.T.sitePlace x)

open Classical in
/-- The free sites in the separate chart factor. -/
@[expose] noncomputable def chartSites (B : Finset G') (m : Finset (Mark G G'))
    (o : G') : Finset G :=
  (X.free B m).filter fun x => X.T.blockOf X.g X.T' x = o ∧
    ¬ X.Near m 14 (X.T.sitePlace x)

open Classical in
/-- Sites held in physical coordinates. Their second cutoffs occur in the integrand. -/
@[expose] noncomputable def physicalSites (B : Finset G')
    (C : Finset (StepLabel G G')) : Finset G :=
  let m := StepOn.patternOf C
  markSites X B m ∪ (C.filter hasAttachment).biUnion
    (fun l => attachmentSites X B m (X.place l))

open Classical in
/-- Sites read either in physical coordinates or in moving chart coordinates. -/
@[expose] noncomputable def readSites (B : Finset G') (C : Finset (StepLabel G G')) : Finset G :=
  physicalSites X B C ∪ C.biUnion fun l => match l with
    | .chart o => chartSites X B (StepOn.patternOf C) o
    | _ => ∅

theorem physical_subset_read (B : Finset G') (C : Finset (StepLabel G G')) :
    physicalSites X B C ⊆ readSites X B C := by
  classical
  exact Finset.subset_union_left

theorem read_subset_free (B : Finset G') (C : Finset (StepLabel G G')) :
    readSites X B C ⊆ X.free B (StepOn.patternOf C) := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hxl).1
  · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp h
    cases l <;> simp_all [chartSites]

private theorem cutB_zero (hu : 0 < X.u) (hK : 0 < X.Kc) {v : ℝ}
    (hv : (3 * X.Kc * X.u)^2 ≤ v) : X.cutB v = 0 := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, _, hzero, _⟩ := hc ((2*X.Kc*X.u)^2) ((3*X.Kc*X.u)^2) (by
    have hp := mul_pos hK hu
    nlinarith [sq_pos_of_pos hp])
  exact hzero v hv

private theorem att_small (s : StepState n G G') (P : Finset G')
    (hu : 0 < X.u) (hK : 0 < X.Kc) (h : X.att s P ≠ 0) :
    ∀ x ∈ attachmentSites X s.B s.m P, X.turnSq s.V s.q x ≤ (3*X.Kc*X.u)^2 := by
  classical
  intro x hx
  by_contra! hh
  exact h (Finset.prod_eq_zero hx (cutB_zero X hu hK hh.le))

private theorem marked_small (s : StepState n G G') (act : Finset (EdgeOf G))
    (A : G' → Option Lattice) (hu : 0 < X.u) (hK : 0 < X.Kc) (h : X.marked s act A ≠ 0) :
    ∀ x ∈ markSites X s.B s.m, X.turnSq s.V s.q x ≤ (3*X.Kc*X.u)^2 := by
  classical
  intro x hx
  by_contra! hh
  have hz : ∏ y ∈ markSites X s.B s.m, X.cutB (X.turnSq s.V s.q y) = 0 :=
    Finset.prod_eq_zero hx (cutB_zero X hu hK hh.le)
  apply h
  unfold StepOn.marked
  rw [show (∏ y ∈ (X.free s.B s.m).filter (fun y => X.Near s.m 20 (X.T.sitePlace y)),
    X.cutB (X.turnSq s.V s.q y)) = 0 from hz, mul_zero]

private theorem factor_attachment (s : StepState n G G') (l : StepLabel G G')
    (ha : hasAttachment l) (h : X.factor s l ≠ 0) : X.att s (X.place l) ≠ 0 := by
  intro hz
  apply h
  cases l <;> simp_all [hasAttachment, StepOn.factor, StepOn.beyond]

/-- The support premise of density transfer on the held physical spins follows directly from the
second cutoffs, including the compulsory factor. -/
theorem integrand_physical_small (B : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (A : G' → Option Lattice) (q : Config G n)
    (hu : 0 < X.u) (hK : 0 < X.Kc) (h : X.integrand B C V A q ≠ 0) :
    ∀ x ∈ physicalSites X B C, X.turnSq V q x ≤ (3 * X.Kc * X.u)^2 := by
  classical
  let s : StepState n G G' := ⟨B, StepOn.patternOf C, V, q⟩
  let act := (X.edges B).filter fun e => StepLabel.fineMark e true ∈ C
  have hm : X.marked s act A ≠ 0 := by
    intro hz
    apply h
    simp [StepOn.integrand, s, act, hz]
  have hf l (hl : l ∈ C) : X.factor s l ≠ 0 := by
    intro hz
    apply h
    have hp := Finset.prod_eq_zero hl hz
    simp [StepOn.integrand, s, hp]
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact marked_small X s act A hu hK hm x hx
  · obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hl, ha⟩ := Finset.mem_filter.mp hl
    exact att_small X s (X.place l) hu hK (factor_attachment X s l ha (hf l hl)) x hx

end SigmaModel.IntegralBase



