module

public import SigmaModel.Proofs.Hist.ObservationMatch.Assembly
public import SigmaModel.Proofs.Hist.ObservationMatch.LiteralPass

/-!
# Matched observation history rules

`HistoryObservationMatch`, P2:L1769, P2:L2139–2150 and P2:L2176. The rules
are compared around each test stencil and extended to the large match.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.FineMatch

namespace SigmaModel.HistoryObservationMatch

private theorem mem_own_neighbourhood {R : ℕ} [NeZero R] {F : Finset (Site R R)}
    {s : ℕ} {x : Site R R} (hx : x ∈ F) : x ∈ neighbourhood F s :=
  mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩

private theorem cutoff_period {g : Grid} (hg : g.Legal) {r : ℕ} (hr : r ≤ g.coarse) :
    r ≤ g.fine :=
  hr.trans ((Nat.le_mul_of_pos_left g.coarse (by have := hg.2.1; omega)).trans hg.2.2.1)

private theorem pass_margins (p : AllocationParams) {g g' : Grid}
    {l s₀ L : ℕ} (hL : g.L = L)
    (hl : 2 * s₀ + (20 + 8 * (L + p.radius + p.j₀ + p.tests.rcut + 1)) ≤ l)
    (hR : 2 * s₀ + (20 + 8 * (L + p.radius + p.j₀ + p.tests.rcut + 1)) ≤ g.coarse)
    (hR' : 2 * s₀ + (20 + 8 * (L + p.radius + p.j₀ + p.tests.rcut + 1)) ≤ g'.coarse) :
    PassMargins p g g' l s₀ :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem grown_margin {K d N : ℕ} (hK : 2 ≤ K) (hN : K * (d + 1) ≤ N) :
    2 * d + K ≤ N := by
  rw [Nat.mul_add, Nat.mul_one] at hN
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right d hK) K).trans hN

private theorem offsets_restrict {g g' : Grid} {A F : Finset g.Y} {A' F' : Finset g'.Y}
    {l s : ℕ} {m : Match A A' l} {m₁ : Match F F' s} (P : RulePatchMap g.index id g'.index id m)
    (P₁ : RulePatchMap g.index id g'.index id m₁) (hP : P.GridOffsets)
    (hin : neighbourhood F s ⊆ neighbourhood A l) (hsign : m₁.sign = m.sign)
    (hf : ∀ (x : {x : g.X // g.index x ∈ neighbourhood F s})
      (hx : g.index x.val ∈ neighbourhood A l), (P₁.fine x).val = (P.fine ⟨x.val, hx⟩).val) :
    P₁.GridOffsets := by
  intro x i
  have h := hP ⟨x.val, hin x.property⟩ i
  dsimp only at h ⊢
  rw [hf x (hin x.property), hsign]
  exact h

/-- P2:L1769, P2:L2139–2150 and P2:L2176. -/
theorem proof : HistoryObservationMatch.Stmt := by
  classical
  intro n _ φ hφ t ht cτ cm L j₀ M hL C C₁ c₁ C₂ c₂ _ _ _ _ _
  let p : AllocationParams := ⟨t, φ, C, C₁, c₁, C₂, c₂, M, j₀⟩
  let K := 20 + 8 * (L + p.radius + p.j₀ + t.rcut + 1)
  have hK : 20 ≤ K := by dsimp only [K]; omega
  refine ⟨K, by omega, ?_⟩
  intro s₀ k D b θ B _ _ _ _ a a' ha ha' hsize hsize' same hc rules rules'
    hF hF' hp hM E E' budget cap budget' cap' A A' l _ hl m hm P hP
  subst same
  obtain ⟨hg, hgL, haj, haM, haA, hS⟩ := ha
  obtain ⟨hg', hgL', haj', haM', haA', hS'⟩ := ha'
  have hgL₀ : a.g.L = a'.g.L := hgL.trans hgL'.symm
  have hs : PassMargins p a.g a'.g l s₀ :=
    pass_margins p hgL (grown_margin (by omega : 2 ≤ K)
      ((Nat.mul_le_mul_left K (show s₀ + 1 ≤ D + s₀ + 1 by omega)).trans hl))
      (grown_margin (by omega : 2 ≤ K) hsize) (grown_margin (by omega : 2 ≤ K) hsize')
  have hlD : 20 * (D + 1) ≤ l :=
    (Nat.mul_le_mul_right (D + 1) hK).trans
      ((Nat.mul_le_mul_left K (show D + 1 ≤ D + s₀ + 1 by omega)).trans hl)
  have hR := cutoff_period hg (r := 3) hg.1
  have hR' := cutoff_period hg' (r := 3) hg'.1
  let pd := a.g.movePassData φ t cτ cm b θ a.A a.S a.j₀ a.M
  let pd' := a'.g.movePassData φ t cτ cm b θ a'.A a'.S a'.j₀ a'.M
  have hpatch (j : a.g.TestLabel) : pd.patch j = a.g.guardPatch p.radius j := by
    change a.g.testPatch a.A a.j₀ t.rcut j ∪ a.g.guardPatch (passRadius a.M a.j₀ t.rcut) j =
      a.g.guardPatch p.radius j
    rw [haA, haj, haM]
    exact literal_patch_eq_guard hg t φ C C₁ c₁ C₂ c₂ M j₀ j
  have hpatch' (j : a'.g.TestLabel) : pd'.patch j = a'.g.guardPatch p.radius j := by
    change a'.g.testPatch a'.A a'.j₀ t.rcut j ∪ a'.g.guardPatch (passRadius a'.M a'.j₀ t.rcut) j =
      a'.g.guardPatch p.radius j
    rw [haA', haj', haM']
    exact literal_patch_eq_guard hg' t φ C C₁ c₁ C₂ c₂ M j₀ j
  let Rel := LabelMatch m.equiv P.fine
  have hlabels (j : a.g.TestLabel) (j' : a'.g.TestLabel) (hj : Rel j j')
      (h : pd.patch j ⊆ neighbourhood A (l / 2) ∨ pd'.patch j' ⊆ neighbourhood A' (l / 2)) :
      (pd.patch j ⊆ neighbourhood A (l / 2)) ∧ (pd'.patch j' ⊆ neighbourhood A' (l / 2)) ∧
      MatchedSets m.equiv (pd.patch j) (pd'.patch j') := by
    rw [hpatch, hpatch'] at h ⊢
    have hscan := hs.scan
    exact guard_match (hj.ends P.fine_block) (by omega) h
  have hleft (j : a.g.TestLabel) (hj : pd.patch j ⊆ neighbourhood A (l / 2)) :
      ∃ j', Rel j j' :=
    label_exists_right hg hR m.adjacency ((fineSites P hg hg' hP).adjacency hR hR') j
      (fun Y hy => nbhd_mono (by omega) (hj (by rw [hpatch]; exact testEnds_subset_guard _ _ hy)))
  have hright (j' : a'.g.TestLabel) (hj' : pd'.patch j' ⊆ neighbourhood A' (l / 2)) :
      ∃ j, Rel j j' := by
    have hAdj (x y : neighbourhood A' l) :
        siteDist (m.equiv.symm x).val (m.equiv.symm y).val = 1 ↔ siteDist x.val y.val = 1 := by
      simpa only [Equiv.apply_symm_apply] using (m.adjacency (m.equiv.symm x) (m.equiv.symm y)).symm
    obtain ⟨j, hj⟩ := label_exists_right hg' hR' hAdj
      ((fineSites P hg hg' hP).symm.adjacency hR' hR) j'
      (fun Y hy => nbhd_mono (by omega) (hj' (by rw [hpatch']; exact testEnds_subset_guard _ _ hy)))
    exact ⟨j, by simpa only [Rel, SignedSites.symm, fineSites, Equiv.symm_symm] using hj.symm⟩
  refine assemble (s := 10 * (D + 1)) (observationData a φ t cm b rules E budget cap)
    (observationData a' φ t cm b rules' E' budget' cap') P pd pd' (B := B)
    (fun j => (hF.2.1 j).2.1) (fun j => (hF'.2.1 j).2.1) hp
    (fun j => (hF.2.1 j).2.2.2.2.2.2.2.2.2.2.1)
    (fun j => (hF'.2.1 j).2.2.2.2.2.2.2.2.2.2.1) (by omega)
    Rel hleft hright (fun _ _ _ h h' => LabelMatch.right_unique hg' hR' h h')
    (fun _ _ _ h h' => LabelMatch.right_unique hg hR h.symm h'.symm)
    (fun j j' hj hh => ⟨(hlabels j j' hj hh).1, (hlabels j j' hj hh).2.1,
      (hlabels j j' hj hh).2.2.mem⟩) ?_
    (fine_cutoffs P hg hg' hP hR hR' (cutoff_period hg hs.sourceCutoff)
      (cutoff_period hg' hs.targetCutoff))
    (noise_cutoffs P hg hg' hP hφ)
  intro j j' hj hj₀ m₁ P₁ hgrid hsign hf ho
  have hne : (pd.patch j).Nonempty := by rw [hpatch]; exact guard_nonempty _ _
  have hin : neighbourhood (pd.patch j) (10 * (D + 1)) ⊆ neighbourhood A l := by
    intro Y hY
    obtain ⟨Z, hZ, hd⟩ := mem_nbhd.mp hY
    exact nbhd_mono (by omega) (nbhd_of_dist (hj₀ hZ) hd)
  refine hM j j' _ le_rfl hne m₁ hgrid P₁ ?_ fun r r' hr => ?_
  · exact offsets_restrict P P₁ hP hin hsign hf
  · have hinner : a.g.guardPatch p.radius j ⊆ neighbourhood A (l / 2) := by
      rwa [← hpatch]
    let H := readPatch_guard (P := P) hg (hj.ends P.fine_block) hs.scan hinner
    have hagree : H.Agree r r' := by
      refine ⟨fun x => ?_, fun Y => ?_⟩
      · have hmem : a.g.index x.val ∈ pd.patch j := by rw [hpatch]; exact x.property
        let x₁ : {x : a.g.X // a.g.index x ∈ neighbourhood (pd.patch j) (10 * (D + 1))} :=
          ⟨x.val, mem_own_neighbourhood hmem⟩
        exact (hr.1 x₁).trans (congrArg r'.1 (hf x₁ (H.sets.left _ x.property)))
      · have hmem : Y.val ∈ pd.patch j := by rw [hpatch]; exact Y.property
        let Y₁ : {Y : a.g.Y // id Y ∈ neighbourhood (pd.patch j) (10 * (D + 1))} :=
          ⟨Y.val, mem_own_neighbourhood hmem⟩
        exact (hr.2 Y₁).trans (congrArg r'.2 ((ho Y₁ (H.sets.left _ Y.property)).trans
          (observation_val P ⟨Y.val, H.sets.left _ Y.property⟩)))
    change a.A.extendedPass φ t cτ cm (passRadius a.M a.j₀ t.rcut) b θ a.S j r.1 r.2 =
      a'.A.extendedPass φ t cτ cm (passRadius a'.M a'.j₀ t.rcut) b θ a'.S j' r'.1 r'.2
    rw [haA, haA', haM, haj, haM', haj']
    exact literalPass_eq p hg hg' hR hR' hgL₀ hP hφ ht.2.2.2.2.1 hS hS' hs hc
      cτ cm b θ hj hinner hagree

end SigmaModel.HistoryObservationMatch
