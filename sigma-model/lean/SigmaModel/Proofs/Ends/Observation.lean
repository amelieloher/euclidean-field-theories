module

public import SigmaModel.Proofs.Ends.ObservedSelectors

/-!
# p.cpt.moves (n=3, observation stage, P2:L1651–1769)
Matches, symmetries and the statement of the selectors.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

open Bg.PathGeometry Replace.Compare

/-- The selectors of the mixture. -/
def observedSelector {g : Grid} (c : g.TestLabel → g.Y) (A : g.TestLabel → Finset g.Y)
    (F : g.X → ℕ → (Config (g.X ⊕ g.X) 3 → ℝ) → MoveRule g.X g.Y g.Y g.index id 3)
    (N : g.Y → MoveRule g.X g.Y g.Y g.index id 3)
    (w : Bool → g.X → ℕ → Config (g.X ⊕ g.X) 3 → ℝ) (ρ ρ₂ kf : ℕ) (j : g.TestLabel) :
    MoveRule g.X g.Y g.Y g.index id 3 :=
  MoveRule.mixture (c j) (neighbourhood (A j) ρ₂) (observedFamily F N w (A j) ρ kf)

/-- One label against one label. P2:L1769. -/
theorem observedSelector_matches {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L)
    (hfine : CompactFineMatch.Stmt) {d : Tests} {U : Config g.X 3 → ℝ} {U' : Config g'.X 3 → ℝ}
    {Cw dstar : ℝ} {Bw : ℕ → ℝ} {kf D₁ Dsw : ℕ} {same : Bool}
    {w : Bool → g.X → ℕ → Config (g.X ⊕ g.X) 3 → ℝ}
    {w' : Bool → g'.X → ℕ → Config (g'.X ⊕ g'.X) 3 → ℝ}
    (hw : ReplacementWeights d U Cw dstar Bw kf D₁ Dsw w)
    (hw' : ReplacementWeights d U' Cw dstar Bw kf D₁ Dsw w')
    (hww : ReplacementWeightsAgree kf D₁ same w w')
    (hsame : same = true → g.fine = g'.fine) (hcross : same = false → g.fine ≤ g'.fine)
    (hside : 100 * (D₁ + 1) ≤ g.coarse) (hside' : 100 * (D₁ + 1) ≤ g'.coarse)
    {F : g.X → ℕ → (Config (g.X ⊕ g.X) 3 → ℝ) → MoveRule g.X g.Y g.Y g.index id 3}
    {F' : g'.X → ℕ → (Config (g'.X ⊕ g'.X) 3 → ℝ) → MoveRule g'.X g'.Y g'.Y g'.index id 3}
    {N : g.Y → MoveRule g.X g.Y g.Y g.index id 3}
    {N' : g'.Y → MoveRule g'.X g'.Y g'.Y g'.index id 3}
    (hF : ∀ (A : Finset g.Y) (A' : Finset g'.Y) (S : ℕ) (m : Match A A' S)
        (P : RulePatchMap g.index id g'.index id m), P.GridOffsets → 2 * D₁ ≤ S →
        ∀ y : {x : g.X // g.index x ∈ neighbourhood A S},
        g.index y.val ∈ neighbourhood A (S - 2 * D₁) → ∀ r, r ≤ kf → ∀ w w',
        SquareWeight w y.val r D₁ Bw → SquareWeight w' (P.fine y).val r D₁ Bw →
        (∀ z z', (∀ x : {x : g.X // g.index x ∈ neighbourhood A S},
          z (.inl x.val) = z' (.inl (P.fine x).val) ∧
          z (.inr x.val) = z' (.inr (P.fine x).val)) → w z = w' z') →
        P.rulesAgree (F y.val r w) (F' (P.fine y).val r w') false)
    (hN : ∀ (A : Finset g.Y) (A' : Finset g'.Y) (S : ℕ) (m : Match A A' S)
        (P : RulePatchMap g.index id g'.index id m), P.GridOffsets →
        ∀ Y : neighbourhood A S, P.rulesAgree (N Y.val) (N' (m.equiv Y).val) true)
    {ρ ρ₂ S : ℕ} (hρ₂ : ρ₂ ≤ S) (hρ : ρ + 4 * D₁ ≤ S)
    {c : g.TestLabel → g.Y} {c' : g'.TestLabel → g'.Y} {A : g.TestLabel → Finset g.Y}
    {A' : g'.TestLabel → Finset g'.Y} (j : g.TestLabel) (j' : g'.TestLabel)
    (m : Match (A j) (A' j') S) (hm : m.sameGrid = same)
    (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets) :
    P.rulesAgree (observedSelector c A F N w ρ ρ₂ kf j)
      (observedSelector c' A' F' N' w' ρ ρ₂ kf j') false := by
  have h1 : ρ ≤ S := by omega
  let π₁ : {x : g.X // g.index x ∈ neighbourhood (A j) ρ} ≃
      {x : g'.X // g'.index x ∈ neighbourhood (A' j') ρ} :=
    { toFun := fun x => ⟨(P.fine ⟨x.val, nbhd_mono h1 x.2⟩).val, by
        rw [P.fine_block]
        exact match_nbhd m h1 _ x.2⟩
      invFun := fun x => ⟨(P.fine.symm ⟨x.val, nbhd_mono h1 x.2⟩).val, by
        have h := P.fine_block (P.fine.symm ⟨x.val, nbhd_mono h1 x.2⟩)
        rw [Equiv.apply_symm_apply] at h
        refine (match_nbhd_iff m h1 ⟨_, (P.fine.symm ⟨x.val, nbhd_mono h1 x.2⟩).2⟩).mpr ?_
        exact h ▸ x.2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine rulesAgree_mixture P (nbhd_mono hρ₂) (nbhd_mono hρ₂)
    (fun x => match_nbhd_iff m hρ₂ x)
    (((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr π₁)).sumCongr (matchSites m h1)) ?_
  rintro (⟨high, r, y, hy⟩ | Y)
  · have hr : (r : ℕ) ≤ kf := by have := r.2; omega
    have hyS : g.index y ∈ neighbourhood (A j) S := nbhd_mono h1 hy
    refine hF _ _ S m P hP (by omega) ⟨y, hyS⟩ (nbhd_mono (by omega) hy) r hr _ _
      (hw high y r hr).1 (hw' high _ r hr).1 fun z z' hz => ?_
    obtain ⟨m', hm', he⟩ := hfine g g' hg hg' hL D₁ hside hside' _ _ S m
      (fun h => hsame (hm ▸ h)) (fun h => hcross (hm ▸ h)) P hP (by omega) ⟨y, hyS⟩
      (nbhd_mono (by omega) hy)
    have hself : y ∈ neighbourhood ({y} : Finset g.X) (2 * D₁) :=
      mem_nbhd.mpr ⟨y, by simp, by rw [(dist_zero_iff _ _).mpr rfl]; omega⟩
    have hself0 : y ∈ neighbourhood ({y} : Finset g.X) (2 * D₁ - 2 * D₁) :=
      mem_nbhd.mpr ⟨y, by simp, by rw [(dist_zero_iff _ _).mpr rfl]; omega⟩
    have h := hww _ _ _ m' (hm'.trans hm) le_rfl high r hr ⟨y, hself⟩ hself0 z z' fun x => by
      have hx : g.index x.val ∈ neighbourhood (A j) S := by
        obtain ⟨y', hy', hd⟩ := mem_nbhd.mp x.2
        rw [Finset.mem_singleton.mp hy'] at hd
        have h3 := (CompactMinimumComparison.index_dist_le g hg x.val y).trans hd
        exact nbhd_mono (by omega) (nbhd_of_dist hy h3)
      rw [he x hx]
      exact hz ⟨x.val, hx⟩
    rw [he ⟨y, hself⟩ hyS] at h
    exact h
  · exact rulesAgree_endpoints (hN _ _ S m P hP ⟨Y.val, nbhd_mono h1 Y.2⟩)

theorem grid_symmetry_index {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) {σ : g.Y ≃ g.Y}
    {f : g.X ≃ g.X} (h : g.Symmetry σ f) (x : g.X) : g.index (f x) = σ (g.index x) := by
  rcases h with ⟨a, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, ← CompactLocalCentres.fineTranslate_index g hg hr a x, h2]
    congr 1
    simp [CompactLocalCentres.fineTranslate]
  · have h := CompactLocalCentres.fineOrient_index g hg hr (true, false, false) x
    rw [h1, h2]
    simpa [CompactLocalCentres.fineOrient, CompactLocalCentres.reflectFineAxis,
      CompactLocalCentres.orientSite, CompactLocalCentres.reflectAxis, Prod.map, Prod.swap] using h
  · have h := CompactLocalCentres.fineOrient_index g hg hr (false, false, true) x
    rw [h1, h2]
    simpa [CompactLocalCentres.fineOrient, CompactLocalCentres.reflectFineAxis,
      CompactLocalCentres.orientSite, CompactLocalCentres.reflectAxis, Prod.map, Prod.swap] using h

theorem grid_symmetry_block {g : Grid} {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f) :
    TorusSymmetry σ := by
  rcases h with ⟨a, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl ⟨a, h1⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- The weights have the symmetries of the reference grid; its reflection is a reflection of the
fine torus followed by a translation. -/
theorem weights_grid_symmetry {g : Grid} {kf : ℕ}
    {w : Bool → g.X → ℕ → Config (g.X ⊕ g.X) 3 → ℝ}
    (hsym : ∀ σ : g.X ≃ g.X, TorusSymmetry σ → ∀ high y r, r ≤ kf → ∀ z,
      w high (σ y) r (z ∘ Sum.map σ.symm σ.symm) = w high y r z)
    {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f) (high : Bool) (y : g.X) (r : ℕ)
    (hr : r ≤ kf) (z : Config (g.X ⊕ g.X) 3) :
    w high (f y) r (z ∘ Sum.map f.symm f.symm) = w high y r z := by
  rcases h with ⟨a, _, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hsym f (Or.inl ⟨_, h2⟩) high y r hr z
  · let ν : g.X ≃ g.X := Equiv.prodCongr (Equiv.neg _) (Equiv.refl _)
    let t : g.X ≃ g.X := Equiv.addRight (((g.L : ZMod g.fine) - 1), 0)
    have hf : f = ν.trans t := by
      ext x
      · simp [h2, ν, t]; ring
      · simp [h2, ν, t]
    have h3 := hsym t (Or.inl ⟨_, fun _ => rfl⟩) high (ν y) r hr (z ∘ Sum.map ν.symm ν.symm)
    have h4 := hsym ν (Or.inr (Or.inl fun _ => rfl)) high y r hr z
    rw [← h4, ← h3, hf]
    congr 1
    funext x
    rcases x with x | x <;> rfl
  · exact hsym f (Or.inr (Or.inr h2)) high y r hr z

theorem observedSelector_symmetric {g : Grid} (hg : g.Legal) (hr0 : g.remainder = 0)
    {d : Tests} {U : Config g.X 3 → ℝ} {Cw dstar : ℝ} {Bw : ℕ → ℝ} {kf D₁ Dsw : ℕ}
    {w : Bool → g.X → ℕ → Config (g.X ⊕ g.X) 3 → ℝ}
    (hw : ReplacementWeights d U Cw dstar Bw kf D₁ Dsw w)
    (hsym : ∀ σ : g.X ≃ g.X, TorusSymmetry σ → ∀ high y r, r ≤ kf → ∀ z,
      w high (σ y) r (z ∘ Sum.map σ.symm σ.symm) = w high y r z)
    {F : g.X → ℕ → (Config (g.X ⊕ g.X) 3 → ℝ) → MoveRule g.X g.Y g.Y g.index id 3}
    {N : g.Y → MoveRule g.X g.Y g.Y g.index id 3}
    {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f)
    (hF : ∀ (y : g.X) (r : ℕ), r ≤ kf → ∀ w w',
        SquareWeight w y r D₁ Bw → SquareWeight w' (f y) r D₁ Bw →
        (∀ z, w' (z ∘ Sum.map f.symm f.symm) = w z) →
        RuleCarried σ f σ false (F y r w) (F (f y) r w'))
    (hN : ∀ Y : g.Y, RuleCarried σ f σ true (N Y) (N (σ Y)))
    {ρ ρ₂ : ℕ} {c : g.TestLabel → g.Y} {A : g.TestLabel → Finset g.Y} (j j' : g.TestLabel)
    (hA : A j' = (A j).map σ.toEmbedding) :
    RuleCarried σ f σ false (observedSelector c A F N w ρ ρ₂ kf j)
      (observedSelector c A F N w ρ ρ₂ kf j') := by
  have hσ := grid_symmetry_block h
  let π₁ : {x : g.X // g.index x ∈ neighbourhood (A j) ρ} ≃
      {x : g.X // g.index x ∈ neighbourhood (A j') ρ} :=
    f.subtypeEquiv fun x => by
      rw [hA, grid_symmetry_index hg hr0 h]; exact (symmetry_nbhd hσ).symm
  let π₂ : neighbourhood (A j) ρ ≃ neighbourhood (A j') ρ :=
    σ.subtypeEquiv fun x => by rw [hA]; exact (symmetry_nbhd hσ).symm
  refine ruleCarried_mixture (by rw [hA]; exact symmetry_nbhd_map hσ _ _)
    (((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr π₁)).sumCongr π₂) ?_
  rintro (i | Y)
  · have hr : (i.2.1 : ℕ) ≤ kf := by have := i.2.1.2; omega
    exact hF i.2.2.val i.2.1 hr _ _ (hw i.1 _ _ hr).1 (hw i.1 _ _ hr).1
      (weights_grid_symmetry hsym h i.1 i.2.2.val i.2.1 hr)
  · exact ruleCarried_endpoints (hN Y.val)

/-- The selectors of the observation stage at n=3 from the availability, the smoothed tests, the
constructor for one square, the noise candidate and the fine match. -/
theorem replacementSelectors_of_pieces (havail : CompactReplacementAvailability.Stmt)
    (hweights : CompactReplacementWeights.Stmt) (hsquare : CompactObservedReplacement.Stmt)
    (hnoise : CompactNoiseCandidate.Stmt) (hfine : CompactFineMatch.Stmt) :
    CompactReplacementSelectors.Stmt := by
  obtain ⟨Cw, hCw, hsum, havail⟩ := havail
  intro φ hφ cstar Cstar csp hcs hCs hsp
  obtain ⟨ε, hε, havail⟩ := havail cstar Cstar csp hcs hCs hsp
  refine ⟨ε, hε, ?_⟩
  intro L hL C c agr hC hc hagr π
  obtain ⟨τ₀, ht, ht1, havail⟩ := havail C c agr hC hc hagr π
  obtain ⟨τ₁, hτ₁, hτ₁1, hsquare⟩ := hsquare φ hφ L hL
  obtain ⟨τ₂, hτ₂, hτ₂1, hnoise⟩ := hnoise 3 le_rfl φ hφ L hL
  refine ⟨1, min τ₀ (min τ₁ τ₂), one_pos, le_rfl, lt_min ht (lt_min hτ₁ hτ₂),
    (min_le_left _ _).trans_lt ht1, ?_⟩
  intro ζ τ a1 a2 a3 a4 ν hν hντ
  have a40 := a4.trans (min_le_left _ _)
  have a41 := a4.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a42 := a4.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T₀, hT, havail⟩ := havail ζ τ a1 a2 a3 a40
  obtain ⟨T₁, hT₁, hsmall⟩ := small_T (τ := τ / 32) (K := 1) (by positivity) one_pos
  refine ⟨min T₀ T₁, lt_min hT hT₁, ?_⟩
  intro T a5 a6
  obtain ⟨ω₀, hw₀, hw1, havail⟩ := havail T a5 (a6.trans (min_le_left _ _))
  refine ⟨ω₀, hw₀, hw1, ?_⟩
  intro ω a7 a8 A₀ D₀ hA
  obtain ⟨δ₀, hδ, havail⟩ := havail ω a7 a8 A₀ D₀ hA
  refine ⟨min δ₀ 1, lt_min hδ one_pos, ?_⟩
  intro d hd e1 e2 e3 e4 e5 e6 e7 cτ cm s₀ k₀ hs₀
  obtain ⟨kf, Rmin, dstar, hkf, hds, havail⟩ :=
    havail d hd e1 e2 e3 e4 e5 (e7.trans (min_le_left _ _)) s₀ hs₀
  subst e2 e3 e4 e5 e6
  have hδ0 : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTτ : (8 * d.T) ^ (1 / p) < d.τ / 32 := by
    simpa using hsmall d.T a5 (a6.trans (min_le_right _ _))
  obtain ⟨B₂, m₂, cN, hB₂, hm₂, hcN, N, hN1, hN2, hN3⟩ := hnoise d hd a42 hντ hTτ
  refine ⟨min (d.δ ^ 20 / 4) cN, cN, kf, lt_min (by positivity) hcN, hcN, ?_⟩
  intro Dsw
  obtain ⟨Bw, D₁, hkD, hweights⟩ := hweights C c agr hC hc hagr d hd hTτ
    (e7.trans (min_le_right _ _)) Cw dstar hCw hds
    (fun R _ hR x => hsum R hR d.rate a7 (a8.trans_lt hw1) x) s₀ kf Dsw
  obtain ⟨B₁, m₁, hB₁, hm₁, F, hF1, hF2, hF3⟩ := hsquare Bw kf D₁ hkD
  set ρ := 4 * kf + Dsw + 2 * k₀ with hρ
  set ρ₂ := ρ + 2 * D₁ + 2 * kf + 4 * (d.rcut + 1) + 2 * k₀ with hρ₂
  set k := 2 * k₀ + ρ + 2 * kf with hk
  set side := (2000 : ℝ) * (d.δ ^ (-5/4 : ℝ) + s₀ + 1) with hside
  set D := 2 * k₀ + ρ₂ + Rmin + ⌈side⌉₊ + 1 with hD
  set over : ℕ := (4 * (L + 1) ^ 2 + 6) * (4 * k + 1) ^ 2 with hover
  set B := B₁ + B₂ + (over : ℝ) with hB
  set M : ℕ := (2 * ((kf + 1) * (L + 1) ^ 2) + 1) * (2 * (2 * k₀ + ρ) + 1) ^ 2 with hM
  have hB12 : B₁ + B₂ ≤ B := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨B, min m₁ m₂ / M, 1, k, D, by linarith, div_pos (lt_min hm₁ hm₂) (by positivity),
    le_rfl, by omega, by omega, ?_⟩
  intro b hb Cpass ref href hrem hrefS
  have hτ : 0 < d.τ := a3
  -- the fine side is larger than the coarse side
  have hfineside : ∀ g : Grid, g.Legal → g.coarse ≤ g.fine := by
    intro g hg
    have h2 := hg.2.1
    have h3 := hg.2.2.1
    nlinarith
  have hav : ∀ (a : ObservationMoveInput 3) (Kbar : Matrix a.g.X a.g.X ℝ),
      a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      IsQuadratic cstar Cstar csp Kbar → SparseDefect ε csp a.I.K Kbar →
      (∀ v x y, Kbar (x + v) (y + v) = Kbar x y) →
      LocalAvailability d a.I.U Cw dstar kf := by
    intro a Kbar ha b4 b5 b6 q hq x high hx
    obtain ⟨h1, _, h3, h4, _⟩ := ha
    have hR := hfineside a.g h1
    have hR3 : side ≤ a.g.fine := by
      have h1 : (⌈side⌉₊ : ℝ) ≤ a.g.fine := by exact_mod_cast (by omega : ⌈side⌉₊ ≤ a.g.fine)
      exact (Nat.le_ceil side).trans h1
    obtain ⟨y, r, q', h1, h2, h3, h4, h5, h6, h7⟩ := havail a.g.fine (by omega) (by omega) hR3
      a.I.U a.I.K Kbar h4.1 h4.2.1 h4.2.2.1 b4 b5 b6 h4.2.2.2.2 q hq x high hx
    have hpow : ∀ (v : Config a.g.X 3) (P : Finset a.g.X),
        (∑ e : Bond a.g.fine, if e.1 ∈ P ∨ e.tip ∈ P then chord v e ^ p else 0) =
          replacementPower v P := by
      intro v P
      unfold replacementPower touchingBonds
      rw [Finset.sum_filter]
    refine ⟨y, r, q', h1, h2, h3, h4, h6, ?_⟩
    simp only [hpow] at h7
    cases high with
    | true =>
      simp only [ite_true] at h7
      exact Or.inl h7.1
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h7
      refine h7.1.imp id fun h => ⟨rfl, ?_⟩
      exact h.imp_left fun h e he => h e (by simpa [touchingBonds] using he)
  have hzero : SparseDefect ε csp ref.I.K ref.I.K := by
    intro x l _ _
    simp only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, ciSup_const, Finset.sum_const_zero]
    positivity
  have hav' := hav ref ref.I.K href href.2.2.2.1.2.2.1 hzero
    (reference_translation le_rfl hτ href.2.2.2.1.1 href.2.2.2.1.2.1 hrefS)
  let patch := fun (a : ObservationMoveInput 3) (j : a.g.TestLabel) =>
    (a.g.movePassData φ d cτ cm b 1 a.A a.S a.j₀ a.M).patch j
  let sel := fun (a : ObservationMoveInput 3) (w : Bool → a.g.X → ℕ → Config (a.g.X ⊕ a.g.X) 3 → ℝ)
      =>
    observedSelector a.g.testCentre (patch a) (F a.g) (N a.g) w ρ ρ₂ kf
  have hall : ∀ a : ObservationMoveInput 3,
      a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      LocalAvailability d a.I.U Cw dstar kf → ∀ w,
      ReplacementWeights d a.I.U Cw dstar Bw kf D₁ Dsw w →
      a.Selectors φ d cτ cm b B (min (d.δ ^ 20 / 4) cN) 0 cN (min m₁ m₂ / M) k k₀ kf D Dsw false
        (sel a w) := by
    intro a ha hav w hw
    obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := ha
    have h := observedSelectors (a := a) (φ := φ) (cτ := cτ) (cm := cm) (B := B) hd h1 hb h6 hav hw
      hB₁ hB₂ hm₁ hm₂ (τ₀ := τ₁) a41 hTτ (F := F a.g) (N := N a.g)
      (fun y r hr w hw => by
        obtain ⟨g1, g2, g3⟩ := hF1 a.g h1 h2 (by omega) y r hr w hw
        exact ⟨g1, g2 d a41, g3⟩)
      (hN1 a.g h1 h2) (ρ := ρ) (ρ₂ := ρ₂) (k := k) (D := D) (by omega) le_rfl le_rfl (by omega)
      hB12 (by
        rw [h2]
        exact le_add_of_nonneg_left (by linarith))
    rw [h2] at h
    exact h
  have hmatch : ∀ a a' : ObservationMoveInput 3,
      a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      a'.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 → ∀ w w',
      ReplacementWeights d a.I.U Cw dstar Bw kf D₁ Dsw w →
      ReplacementWeights d a'.I.U Cw dstar Bw kf D₁ Dsw w' → ∀ same,
      ReplacementWeightsAgree kf D₁ same w w' →
      (same = true → a.g.fine = a'.g.fine) → (same = false → a.g.fine ≤ a'.g.fine) →
      a.SelectorsMatch a' φ d cτ cm b D false same (sel a w) (sel a' w') := by
    intro a a' ha ha' w w' hw hw' same hww hs hc j j' S hS _ m hm P hP
    have hL' : a.g.L = a'.g.L := ha.2.1.trans ha'.2.1.symm
    have h3 := ha.2.2.1
    have h3' := ha'.2.2.1
    exact observedSelector_matches ha.1 ha'.1 hL' hfine hw hw' hww hs hc (by omega) (by omega)
      (hF2 a.g a'.g ha.1 ha'.1 ha.2.1 ha'.2.1 (by omega) (by omega))
      (hN2 a.g a'.g ha.1 ha'.1 ha.2.1 ha'.2.1) (by omega) (by omega) j j' m hm P hP
  have hR' := hfineside ref.g href.1
  have hD' := href.2.2.1
  obtain ⟨w', hw', hww', hsym, hweights⟩ := hweights ref.g.fine (by omega) ref.I.U
    href.2.2.2.1.1 href.2.2.2.1.2.2.2.2 hrefS
  refine ⟨sel ref w', hall ref href hav' w' hw',
    hmatch ref ref href href w' w' hw' hw' true hww' (fun _ => rfl) (by simp), ?_, ?_⟩
  · intro σ f h j j' hpatch _
    exact observedSelector_symmetric href.1 hrem hw' hsym h
      (hF3 ref.g href.1 href.2.1 (by omega) σ f h hrem)
      (hN3 ref.g href.1 href.2.1 hrem σ f h) j j' hpatch
  intro a Kbar ha hQb hsp' htr hle hMM
  have hR := hfineside a.g ha.1
  have hDa := ha.2.2.1
  obtain ⟨w, hw, hww, hwc⟩ := hweights a.g.fine (by omega) hle a.I.U ha.2.2.2.1.1
    ha.2.2.2.1.2.2.2.2 hMM
  exact ⟨sel a w, hall a ha (hav a Kbar ha hQb hsp' htr) w hw,
    hmatch a a ha ha w w hw hw true hww (fun _ => rfl) (by simp),
    hmatch a ref ha href w w' hw hw' false hwc (by simp) (fun _ => hle)⟩

end
end SigmaModel
