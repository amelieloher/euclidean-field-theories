module

public import SigmaModel.Proofs.Hist.ObservationMatch.AllocationReadout
public import SigmaModel.Proofs.Hist.ObservationMatch.PassReadout
public import SigmaModel.Proofs.Hist.ObservationMatch.Cutoffs

/-!
# Equality of the literal raw passes

P2:L1136–1166 and P2:L1769. Incoming tests use allocation rows and reserved
outgoing tests use allocation columns.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPenaltyRegularity SigmaModel.Hist

namespace SigmaModel.HistoryObservationMatch

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l n : ℕ} {m : Match A A' l}
  {P : RulePatchMap g.index id g'.index id m}
  {r : State g.X g.Y n} {r' : State g'.X g'.Y n}
  {S : Config g.Y n → Config g.X n} {S' : Config g'.Y n → Config g'.X n}

private theorem input_pass_eq (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hR' : 3 ≤ g'.fine) (hL : g.L = g'.L) (hP : P.GridOffsets) (hφ : IsBump p.bump)
    (b θ : ℝ) {j : g.InputChord} {j' : g'.InputChord}
    (hj : LabelMatch m.equiv P.fine (.inl j) (.inl j'))
    {H : ReadPatch P (g.guardPatch p.radius (.inl j)) (g'.guardPatch p.radius (.inl j'))}
    (B : ReadBonds H) (h : H.Agree r r')
    (hS : ∀ x : {x : g.X // g.index x ∈ g.guardPatch p.radius (.inl j)},
      g.index x.val ∈ g.testEnds (.inl j) → S r.2 x.val = S' r'.2 (H.fine x).val) :
    (p.alloc g).pass p.bump p.tests b θ r.1 r.2 (S r.2) (.inl j) =
      (p.alloc g').pass p.bump p.tests b θ r'.1 r'.2 (S' r'.2) (.inl j') := by
  let j₀ : LocalInputs (g.guardPatch p.radius (.inl j)) :=
    ⟨j, fun _ hy => testEnds_subset_guard _ _ hy⟩
  have hj' : (B.input j₀).val = j' :=
    Sum.inl.inj (LabelMatch.right_unique hg' hR' (B.input_match j₀) hj)
  have h₁ := B.H_row p hL j₀ (a_row_guard p hg j)
    (fun e he => a_row_guard p hg' j' e (by rwa [← hj']))
    (fun e => p.tests.B p.tests.δ (chord r.2 e))
    (fun e => p.tests.B p.tests.δ (chord r'.2 e))
    (fun e => by rw [B.coarseChord_eq h e])
  have h₂ := B.J_row p hg hg' hP hφ j₀
    (fun x => p.tests.B (p.tests.kpen * p.tests.δ) (residualChord r.1 (S r.2) x))
    (fun x => p.tests.B (p.tests.kpen * p.tests.δ) (residualChord r'.1 (S' r'.2) x))
    (fun x hx => by rw [residualChord, residualChord, h.fine x, hS x hx])
  have h₃ := B.inputChord_eq h hg hg' hP hφ j₀
  have h₄ := B.input_scale p.tests j₀
  rw [hj'] at h₁ h₂ h₃ h₄
  change Real.exp (-b * p.tests.ζ * _) = Real.exp (-b * p.tests.ζ * _)
  rw [h₁, h₂, h₃, h₄]

theorem rawPass_eq (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hR' : 3 ≤ g'.fine) (hL : g.L = g'.L) (hP : P.GridOffsets) (hφ : IsBump p.bump)
    (hsize : 2 * (p.tests.rcut + 1) ≤ g.coarse) (hsize' : 2 * (p.tests.rcut + 1) ≤ g'.coarse)
    (b θ : ℝ) {j : g.TestLabel} {j' : g'.TestLabel}
    (hj : LabelMatch m.equiv P.fine j j')
    {H : ReadPatch P (g.guardPatch p.radius j) (g'.guardPatch p.radius j')}
    (B : ReadBonds H) (h : H.Agree r r')
    (hS : ∀ x : {x : g.X // g.index x ∈ g.guardPatch p.radius j},
      g.index x.val ∈ g.testEnds j → S r.2 x.val = S' r'.2 (H.fine x).val) :
    (p.alloc g).pass p.bump p.tests b θ r.1 r.2 (S r.2) j =
      (p.alloc g').pass p.bump p.tests b θ r'.1 r'.2 (S' r'.2) j' := by
  have eLoc {k : Grid} (e : Bond k.coarse) (label : k.TestLabel)
      (h₁ : e.1 ∈ k.testEnds label) (h₂ : e.tip ∈ k.testEnds label) :
      e.1 ∈ k.guardPatch p.radius label ∧ e.tip ∈ k.guardPatch p.radius label :=
    ⟨testEnds_subset_guard _ _ h₁, testEnds_subset_guard _ _ h₂⟩
  have hrad : max (2 * p.M + 4) (p.tests.rcut + 1) ≤ p.radius := by
    unfold AllocationParams.radius passRadius
    omega
  cases hj with
  | fineInput hj => exact input_pass_eq p hg hg' hR' hL hP hφ b θ (.fineInput hj) B h hS
  | noiseInput hj => exact input_pass_eq p hg hg' hR' hL hP hφ b θ (.noiseInput hj) B h hS
  | @outgoing e e' hj =>
    let e₀ : LocalCoarseBonds (g.guardPatch p.radius (.inr (.inl (.inl e)))) :=
      ⟨e, eLoc e _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))⟩
    have he := BondMatch.right_unique hg'.1 (B.coarseBond_match e₀) hj
    have hd := B.coarseChord_eq h e₀
    rw [he] at hd
    change Real.exp (-b * p.tests.ζ * p.tests.B p.tests.δ (chord r.2 e) / 4) =
      Real.exp (-b * p.tests.ζ * p.tests.B p.tests.δ (chord r'.2 e') / 4)
    rw [hd]
  | @reserve e e' hj =>
    let e₀ : LocalCoarseBonds (g.guardPatch p.radius (.inr (.inl (.inr (.inl e))))) :=
      ⟨e, eLoc e _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))⟩
    have he := BondMatch.right_unique hg'.1 (B.coarseBond_match e₀) hj
    have hd := B.coarseChord_eq h e₀
    have hs := B.H_column p hg hg' hL e₀
      (fun Y hY => mem_guard_of_dist (Finset.mem_insert_self _ _) (hY.trans (by omega)))
      (fun Y hY => mem_guard_of_dist (Finset.mem_insert_self e'.1 _) (by rw [he] at hY; omega))
    rw [he] at hd hs
    change Real.exp (-b * p.tests.ζ * (θ - 1 / 4 - ∑ j, (p.alloc g).H j e) *
        p.tests.B p.tests.δ (chord r.2 e)) =
      Real.exp (-b * p.tests.ζ * (θ - 1 / 4 - ∑ j, (p.alloc g').H j e') *
        p.tests.B p.tests.δ (chord r'.2 e'))
    rw [hs, hd]
  | @residual x x' hj =>
    let x₀ : {z : g.X // g.index z ∈ g.guardPatch p.radius (.inr (.inl (.inr (.inr x))))} :=
      ⟨x, testEnds_subset_guard _ _ (Finset.mem_singleton_self _)⟩
    have he : (H.fine x₀).val = x' := SiteMatch.right_unique (f := P.fine) (x := x)
      ⟨H.sets.left _ x₀.property, rfl⟩ hj
    have hd : residualChord r.1 (S r.2) x = residualChord r'.1 (S' r'.2) (H.fine x₀).val := by
      unfold residualChord
      rw [h.fine x₀, hS x₀ (Finset.mem_singleton_self _)]
    have hs := B.J_column p hg hg' hP hφ x₀
      (fun Y hY => mem_guard_of_dist (Finset.mem_singleton_self _) (hY.trans (by omega)))
      (fun Y hY => mem_guard_of_dist (Finset.mem_singleton_self (g'.index x'))
        (by rw [he] at hY; omega))
    rw [he] at hs hd
    change Real.exp (-b * p.tests.ζ * (1 - ∑ j, (p.alloc g).J j x) *
        p.tests.B (p.tests.kpen * p.tests.δ) (residualChord r.1 (S r.2) x)) =
      Real.exp (-b * p.tests.ζ * (1 - ∑ j, (p.alloc g').J j x') *
        p.tests.B (p.tests.kpen * p.tests.δ) (residualChord r'.1 (S' r'.2) x'))
    rw [hs, hd]
  | @noise Y Y' hj =>
    let Y₀ : g.guardPatch p.radius (.inr (.inr (.inl Y))) :=
      ⟨Y, testEnds_subset_guard _ _ (Finset.mem_singleton_self _)⟩
    have he : (H.coarse Y₀).val = Y' := SiteMatch.right_unique
      ⟨H.sets.left _ Y₀.property, rfl⟩ hj
    have hgY (Z : g.Y) (hZ : Z ∈ ball Y (p.tests.rcut + 1)) :
        Z ∈ g.guardPatch p.radius (.inr (.inr (.inl Y))) := by
      refine Finset.mem_biUnion.mpr ⟨Y, Finset.mem_singleton_self _, ?_⟩
      rw [CompactPass.mem_ball_iff] at hZ ⊢
      exact hZ.trans (by omega)
    have hcut := cutoff_eq (coarseSites m) hg.1 hg'.1 p.tests hsize hsize'
      ⟨Y, H.sets.left _ Y₀.property⟩ (fun Z hZ => H.sets.left _ (hgY Z hZ)) r.2 r'.2
      (fun Z hZ => h.coarse ⟨Z.val, hgY Z.val hZ⟩)
    change p.tests.χ r.2 Y = p.tests.χ r'.2 Y'
    exact hcut.trans (congrArg (p.tests.χ r'.2) he)
  | @wall x x' hj =>
    let x₀ : {z : g.X // g.index z ∈ g.guardPatch p.radius (.inr (.inr (.inr x)))} :=
      ⟨x, testEnds_subset_guard _ _ (Finset.mem_singleton_self _)⟩
    have he : (H.fine x₀).val = x' := SiteMatch.right_unique (f := P.fine) (x := x)
      ⟨H.sets.left _ x₀.property, rfl⟩ hj
    change p.tests.ξ (residualChord r.1 (S r.2) x) =
      p.tests.ξ (residualChord r'.1 (S' r'.2) x')
    rw [residualChord, residualChord, ← he, h.fine x₀, hS x₀ (Finset.mem_singleton_self _)]

end SigmaModel.HistoryObservationMatch
