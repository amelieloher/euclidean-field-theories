module

public import SigmaModel.Proofs.Exp.IntegralBase.ReadAgreement
public import SigmaModel.Proofs.Exp.IntegralBase.LocalInput
public import SigmaModel.Proofs.Exp.IntegralBase.MarkedInput

/-! Locality of factors on the held input coordinates, SelectionIntegralBase L1494–L1505. -/

public section

namespace SigmaModel.IntegralBase

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G')) (s : StepState n G G')
    (q' : Config G n)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hm : s.m = StepOn.patternOf C) (hB : ∀ l ∈ C, X.supp l ⊆ s.B)
    (h : AgreePhysical X C s q')

include hg hc hm hB h in
private theorem att_q_congr (l : StepLabel G G') (hl : l ∈ C) (ha : hasAttachment l) :
    X.att {s with q := q'} (X.place l) = X.att s (X.place l) := by
  classical
  unfold StepOn.att
  apply Finset.prod_congr rfl
  intro x hx
  simp only [StepOn.turnSq, agree_attachment X C s q' hg hc hm hB h hl ha x
    (Finset.mem_filter.mp hx).2]

include hg hc hm hB h in
private theorem profile_q_congr (a : EdgeOf G ⊕ G') (hl : .prof a ∈ C) :
    X.profile q' s.V (X.chosen (fun _ => none) q') a =
      X.profile s.q s.V (X.chosen (fun _ => none) s.q) a := by
  classical
  have hp (x : G) (hx : X.T.blockOf X.g X.T' x ∈ X.place (.prof a)) : q' x = s.q x :=
    agree_attachment X C s q' hg hc hm hB h hl (by cases a <;> trivial) x
      (wide_place_subset X.g X.T' X.M (a := 10) (by norm_num) _ hx)
  cases a with
  | inl e =>
    simp [StepOn.profile,Periods.diff,hp e.1 (by simp [StepOn.place]),
      hp (X.T.tip e) (by simp [StepOn.place])]
  | inr Y =>
    have hchosen : X.chosen (fun _ => none) q' Y = X.chosen (fun _ => none) s.q Y := by
      have he : X.g.mean (fun k => (q' (X.T.siteOf X.g X.T' Y k) : Amb n)) =
          X.g.mean (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
        unfold StepGrid.mean
        apply Finset.sum_congr rfl
        intro k hk
        have hh := hp (X.T.siteOf X.g X.T' Y k) (by
          rw [blockOf_siteOf X.g X.T X.T' hg hc Y hk]
          simp [StepOn.place])
        simp only [hh]
      simp only [StepOn.chosen, he]
    simp [StepOn.profile,hchosen]

include hg hc hm hB h in
private theorem expo_q_congr (havg : X.O.avg = X.g.avg)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {r : ℕ} {δ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (κ : TermKind) (o : G') (P : Finset G') (p : Fin 3) (hl : .term κ o P p ∈ C) :
    X.expo {s with q := q'} κ o P = X.expo s κ o P := by
  classical
  have hfix := agree_fixed X C s q' h
  have hpos : 0 < X.M := by
    have := hg.side_pos
    exact_mod_cast (show (0 : ℝ) < X.M from by
      linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M), Nat.cast_nonneg (α:=ℝ) X.g.side])
  have hP : ∀ x ∈ X.sites P, q' x = s.q x :=
    agree_place_sites X C s q' hg hc hm hB h hl trivial P (Finset.subset_insert _ _)
  have hnear := agree_near_origin X C s q' hg hc hpos hm hB h hl trivial o
    (by simp [StepOn.place])
  cases κ with
  | loc =>
    simp only [StepOn.expo]
    split
    · rw [locExp_q_congr X s q' hg hc havg o hM hfix hnear]
    · rfl
  | mat j => simp only [StepOn.expo,matExp_q_congr X s q' j o P hfix hP]
  | res => simp only [StepOn.expo,resExp_q_congr X s q' o P hfix hP]
  | poly j => simp only [StepOn.expo,polyExp_q_congr X s q' _ o P hg hc hsym hP]
  | smooth => exact smoothExp_q_congr X s q' o P hF hP
  | tail =>
    have ht : X.tailIn {s with q := q'} o P = X.tailIn s o P := by
      apply tailIn_q_congr X s q' o P hg hc hP
      intro e he hw
      have hdist := fine_anchor_distance X hg hc e o hw
      apply mask_q_congr_near X s q' e hR hu X.M hmask
      exact AgreeNear.transfer X s q' hnear (by
        linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)])
    dsimp only [StepOn.expo]
    rw [ht]
    rfl

include hg hc hm hB h in
theorem nonchart_factor_q_congr (havg : X.O.avg = X.g.avg)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (l : StepLabel G G') (hl : l ∈ C) (hn : ∀ o, l ≠ .chart o) :
    X.factor {s with q := q'} l = X.factor s l := by
  classical
  cases l with
  | old P J =>
    have hq : X.K P J q' = X.K P J s.q := by
      apply hK.isLocal P J
      intro x hx
      apply agree_attachment X C s q' hg hc hm hB h hl trivial x
      apply wide_place_subset X.g X.T' X.M (a := 10) (by norm_num) _
      have hx' : x ∈ P := hx
      simp only [StepOn.place]
      split
      · rename_i hP
        simp [hP] at hx'
      · exact Finset.mem_image.mpr ⟨x,hx',rfl⟩
    simp only [StepOn.factor,att_q_congr X C s q' hg hc hm hB h _ hl trivial,hq]
  | prof a =>
    simp only [StepOn.factor,att_q_congr X C s q' hg hc hm hB h _ hl trivial,
      profile_q_congr X C s q' hg hc hm hB h a hl]
  | term k o P p =>
    simp only [StepOn.factor,att_q_congr X C s q' hg hc hm hB h _ hl trivial,
      expo_q_congr X C s q' hg hc hm hB h havg hM hR hu hmask hsym hF k o P p hl]
  | chart o => exact (hn o rfl).elim
  | fineMark | blockMark | outMark => rfl

end SigmaModel.IntegralBase

