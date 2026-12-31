module

public import SigmaModel.Proofs.Compact.LocalCentres.CrossComparison
public import SigmaModel.Proofs.Compact.LocalCentres.Evaluation

/-!
# Simultaneous local centre construction (P2:L1078–1082)

Free patches use the same reference function; the cut patches use the
one-grid representative functions with two orientation marks.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

variable {g g' : Grid} {n j s₀ : ℕ} {τ B η D ηloc Bnear : ℝ}

@[expose] def localTerm (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (s₀ : ℕ) (x : g.X) (a : Bool × Bool) (V : Config g.Y n) : Sph n :=
  (F (localRepresentative g s₀ x a)).F
    (V ∘ patchEmbed (g.index x) ∘ orientSite (2 * j + 1)
      (effectiveOrientation g s₀ (g.index x) a))

@[expose] noncomputable def localAverage (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (s₀ : ℕ) (x : g.X) (V : Config g.Y n) : Sph n :=
  normalizedAvg (localTerm F s₀ x) (fun V => V (g.index x)) V

@[expose] noncomputable def referenceCentre
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (V : Config g.Y n) (x : g.X) : Sph n :=
  referenceAverage g F (offsets g x) (V ∘ patchEmbed (g.index x))

@[expose] noncomputable def cutCentre
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (F' : g'.X → PatchMapData j n τ B η D ηloc Bnear)
    (s₀ : ℕ) (V : Config g.Y n) (x : g.X) : Sph n := by
  classical
  exact if ∀ i, FreeAxis g s₀ (g.index x) i then
    referenceAverage g' F' (offsets g x) (V ∘ patchEmbed (g.index x))
  else localAverage F s₀ x V

theorem localAverage_eval (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (s₀ : ℕ) (x : g.X) (V : Config g.Y n) (hj : 2 * j < g.coarse) :
    localAverage F s₀ x V =
      evaluation (fun a => F (localRepresentative g s₀ x a))
        (fun a => orientRead (x := x) hj (effectiveOrientation g s₀ (g.index x) a)) V := rfl

theorem referenceAverage_eval
    (F' : g'.X → PatchMapData j n τ B η D ηloc Bnear)
    (x : g.X) (V : Config g.Y n) (hj : 2 * j < g.coarse) :
    referenceAverage g' F' (offsets g x) (V ∘ patchEmbed (g.index x)) =
      evaluation (fun a => F' (referenceSite g' (orientOffset g'.L a (offsets g x))))
        (fun a => orientReadInv (x := x) hj a) V := by
  classical
  unfold referenceAverage evaluation normalizedAvg
  have he : averageSpin (referenceTerm g' F' (offsets g x)) (V ∘ patchEmbed (g.index x)) =
      averageSpin (evaluationTerm (fun a => F' (referenceSite g'
        (orientOffset g'.L a (offsets g x)))) (fun a => orientReadInv (x := x) hj a)) V := rfl
  have h₀ : (V ∘ patchEmbed (j := j) (g.index x)) 0 = V (g.index x) := by
    simp [patchEmbed, Bg.reduceSite, Bg.centeredSite, ZMod.valMinAbs_zero]
    change V (g.index x + 0) = V (g.index x)
    rw [add_zero]
  by_cases hz : averageSpin (referenceTerm g' F' (offsets g x))
      (V ∘ patchEmbed (g.index x)) = 0
  · rw [dite_eq_right (not_not_intro hz), dite_eq_right (not_not_intro (he ▸ hz))]
    exact h₀
  · rw [dite_eq_left hz, dite_eq_left (he ▸ hz)]
    apply Subtype.ext
    exact congrArg hat he

theorem localAverage_match (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (hg : g.Legal) {x y : g.X} {s : ℕ} (hj : 2 * j ≤ s) (hR : 2 * j < g.coarse)
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) (hm : g.MatchedSites g x y s m)
    (V V' : Config g.Y n) (hV : m.agree V V') :
    localAverage F s₀ x V = localAverage F s₀ y V' := by
  classical
  have he (a : Bool × Bool) : localTerm F s₀ x a V = localTerm F s₀ y (matchMark m a) V' := by
    unfold localTerm
    rw [sameMatch_localRepresentative hg m hs hs₀ hm a,
      sameMatch_read m hs hs₀ hj hR a V V' hV]
  have hsum : averageSpin (localTerm F s₀ x) V = averageSpin (localTerm F s₀ y) V' := by
    unfold averageSpin
    congr 1
    exact Fintype.sum_equiv (matchMarkEquiv m) _ _ (fun a => congrArg Subtype.val (he a))
  have h₀ : V (g.index x) = V' (g.index y) := by
    let c : neighbourhood ({g.index x} : Finset g.Y) s :=
      ⟨g.index x, (mem_neighbourhood_singleton _ _ _).2 (by simp [siteDist])⟩
    have h := hV c
    rw [show (m.equiv c : g.Y) = g.index y from match_center _ _ m] at h
    exact h
  unfold localAverage normalizedAvg
  by_cases hz : averageSpin (localTerm F s₀ x) V = 0
  · rw [dite_eq_right (not_not_intro hz), dite_eq_right (not_not_intro (hsum ▸ hz))]
    exact h₀
  · rw [dite_eq_left hz, dite_eq_left (hsum ▸ hz)]
    apply Subtype.ext
    exact congrArg hat hsum

theorem referenceAverage_both_signs
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (h₁ : k.1 < g.L) (h₂ : k.2 < g.L) (a b : Bool)
    (q : Config (Patch j) n) :
    referenceAverage g F (orientOffset g.L (a,b,false) k)
      (q ∘ orientSite (2 * j + 1) (a,b,false)) = referenceAverage g F k q := by
  cases a <;> cases b
  · rfl
  · exact referenceAverage_flipSecond g F k h₂ q
  · exact referenceAverage_flipFirst g F k h₁ q
  · have h := referenceAverage_flipFirst g F
      (k.1, g.L - 1 - k.2) h₁ (q ∘ orientSite (2 * j + 1) (false,true,false))
    change referenceAverage g F (g.L - 1 - k.1, g.L - 1 - k.2)
      (q ∘ orientSite (2 * j + 1) (true,true,false)) =
        referenceAverage g F k q
    exact h.trans (referenceAverage_flipSecond g F k h₂ q)

theorem sameMatch_unsigned_read {x y : g.X} {s : ℕ}
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) (hj : 2 * j ≤ s)
    (hR : 2 * j < g.coarse) (V V' : Config g.Y n) (hV : m.agree V V') :
    V ∘ patchEmbed (j := j) (g.index x) =
      V' ∘ patchEmbed (j := j) (g.index y) ∘
        orientSite (2 * j + 1) (decide (m.sign 0 = -1), decide (m.sign 1 = -1), false) := by
  have he := sameMatch_read (s₀ := s₀) m hs hs₀ hj hR (false,false) V V' hV
  have h₀ : effectiveOrientation g s₀ (g.index x) (false,false) = (false,false,false) := rfl
  have h₁ : effectiveOrientation g s₀ (g.index y) (matchMark m (false,false)) =
      (decide (m.sign 0 = -1), decide (m.sign 1 = -1), false) := by
    apply Prod.ext
    · rcases m.sign_ok 0 with e | e
      · simp [effectiveOrientation, matchMark, e]
      · have hf := (sameMatch_free (s₀ := s₀) m hs hs₀ 0 (.inl (by rw [e]; norm_num))).2
        simp [effectiveOrientation, matchMark, e, hf]
    · apply Prod.ext
      · rcases m.sign_ok 1 with e | e
        · simp [effectiveOrientation, matchMark, e]
        · have hf := (sameMatch_free (s₀ := s₀) m hs hs₀ 1 (.inl (by rw [e]; norm_num))).2
          simp [effectiveOrientation, matchMark, e, hf]
      · rfl
  rw [h₀, h₁] at he
  exact he

theorem match_offsets_regular {x y : g.X} {s : ℕ}
    (_hg : g.Legal) (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hm : g.MatchedSites g x y s m)
    (hw : ∀ i, g.width (axis (g.index x) i).val = g.L) :
    offsets g x =
      orientOffset g.L (decide (m.sign 0 = -1), decide (m.sign 1 = -1), false) (offsets g y) := by
  have h (i : Fin 2) :
      axisFineOffset g x i =
        if m.sign i = -1 then g.L - 1 - axisFineOffset g y i else axisFineOffset g y i := by
    obtain ⟨he, h'⟩ := matchedSites_axis m hm i
    rw [hw i] at he h'
    rcases m.sign_ok i with hs | hs
    · simp [hs] at h' ⊢
      exact h'
    · rw [hs] at h' ⊢
      norm_num at h' ⊢
      omega
  apply Prod.ext
  · simpa [orientOffset, offsetReflect, offsets] using h 0
  · simpa [orientOffset, offsetReflect, offsets] using h 1

theorem referenceCentre_match (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (hg : g.Legal) (hr : g.remainder = 0) {x y : g.X} {s : ℕ}
    (hj : 2 * j ≤ s) (hR : 2 * j < g.coarse)
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hm : g.MatchedSites g x y s m)
    (V V' : Config g.Y n) (hV : m.agree V V') :
    referenceCentre F V x = referenceCentre F V' y := by
  have he := sameMatch_unsigned_read (s₀ := 0) m hs (by omega) hj hR V V' hV
  have hoff := match_offsets_regular hg m hm (fun i => by simp [Grid.width, hr])
  unfold referenceCentre
  rw [he, hoff]
  have h₁ : (offsets g y).1 < g.L := by
    simpa [offsets, Grid.width, hr] using axisFineOffset_lt g hg y 0
  have h₂ : (offsets g y).2 < g.L := by
    simpa [offsets, Grid.width, hr] using axisFineOffset_lt g hg y 1
  exact referenceAverage_both_signs F (offsets g y) h₁ h₂
    (decide (m.sign 0 = -1)) (decide (m.sign 1 = -1)) (V' ∘ patchEmbed (g.index y))

theorem cutCentre_match_same
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (F' : g'.X → PatchMapData j n τ B η D ηloc Bnear)
    (hg : g.Legal) (hL : g.L = g'.L) (hsL : 1000 * g.L ≤ s₀)
    {x y : g.X} {s : ℕ} (hj : 2 * j ≤ s) (hR : 2 * j < g.coarse)
    (m : Match ({g.index x} : Finset g.Y) ({g.index y} : Finset g.Y) s)
    (hs : m.sameGrid = true) (hs₀ : s₀ / 100 ≤ s) (hm : g.MatchedSites g x y s m)
    (V V' : Config g.Y n) (hV : m.agree V V') :
    cutCentre F F' s₀ V x = cutCentre F F' s₀ V' y := by
  have hfree : (∀ i, FreeAxis g s₀ (g.index x) i) ↔
      ∀ i, FreeAxis g s₀ (g.index y) i :=
    forall_congr' fun i => sameMatch_free_iff m hs hs₀ i
  unfold cutCentre
  by_cases h : ∀ i, FreeAxis g s₀ (g.index x) i
  · rw [ite_eq_left h, ite_eq_left (hfree.mp h)]
    have he := sameMatch_unsigned_read (s₀ := s₀) m hs hs₀ hj hR V V' hV
    have hoff := match_offsets_regular hg m hm (fun i => freeAxis_width g hg hsL (h i))
    rw [he, hoff, hL]
    have h₁ : (offsets g y).1 < g'.L := by
      have hk := axisFineOffset_lt g hg y 0
      rw [freeAxis_width g hg hsL (hfree.mp h 0), hL] at hk
      exact hk
    have h₂ : (offsets g y).2 < g'.L := by
      have hk := axisFineOffset_lt g hg y 1
      rw [freeAxis_width g hg hsL (hfree.mp h 1), hL] at hk
      exact hk
    exact referenceAverage_both_signs F' (offsets g y) h₁ h₂
      (decide (m.sign 0 = -1)) (decide (m.sign 1 = -1)) (V' ∘ patchEmbed (g.index y))
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hfree.mpr h'))]
    exact localAverage_match F hg hj hR m hs hs₀ hm V V' hV

theorem cutCentre_match_cross
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (F' : g'.X → PatchMapData j n τ B η D ηloc Bnear)
    {x : g.X} {x' : g'.X} {s : ℕ} (hj : 2 * j ≤ s) (hR : 2 * j < g.coarse)
    (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s)
    (hs : m.sameGrid = false) (hs₀ : s₀ / 100 ≤ s) (hm : g.MatchedSites g' x x' s m)
    (V : Config g.Y n) (V' : Config g'.Y n) (hV : m.agree V V') :
    cutCentre F F' s₀ V x = referenceCentre F' V' x' := by
  have hfree : ∀ i, FreeAxis g s₀ (g.index x) i := crossMatch_free m hs hs₀
  have he := crossMatch_read m hs hj hR V V' hV
  have hoff (i : Fin 2) : axisFineOffset g x i = axisFineOffset g' x' i := by
    have h := (matchedSites_axis m hm i).2
    simpa [(m.cross hs).2 i] using h
  have ho : offsets g x = offsets g' x' := Prod.ext (hoff 0) (hoff 1)
  unfold cutCentre referenceCentre
  rw [ite_eq_left hfree, he, ho]

private theorem referenceCentre_translate (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (hg : g.Legal) (hr : g.remainder = 0) (a : g.Y) (V : Config g.Y n) (x : g.X) :
    referenceCentre F (V ∘ Equiv.addRight a) x = referenceCentre F V (fineTranslate g a x) := by
  unfold referenceCentre
  have ho : offsets g (fineTranslate g a x) = offsets g x :=
    Prod.ext (fineTranslate_offset g hg hr a x 0) (fineTranslate_offset g hg hr a x 1)
  rw [ho, fineTranslate_index g hg hr]
  congr 1
  funext p
  unfold patchEmbed
  change V (g.index x + Bg.reduceSite g.coarse g.coarse (Bg.centeredSite p) + a) =
    V (g.index x + a + Bg.reduceSite g.coarse g.coarse (Bg.centeredSite p))
  congr 1
  abel

private theorem read_reference_orient {g : Grid} {n j : ℕ} (hg : g.Legal)
    (hr : g.remainder = 0) (a : Orientation) (V : Config g.Y n) (x : g.X) :
    (V ∘ orientSite g.coarse a) ∘ patchEmbed (j := j) (g.index x) =
      V ∘ patchEmbed (g.index (fineOrient g a x)) ∘ orientSite (2 * j + 1) a := by
  funext p
  change V (orientSite g.coarse a (patchEmbed (g.index x) p)) = _
  rw [patchEmbed, orientSite_add, orientSite_reducePatch, ← fineOrient_index g hg hr]
  rfl

theorem referenceCentre_symmetry (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (hg : g.Legal) (hr : g.remainder = 0) :
    g.ReferenceCentres τ (referenceCentre F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a V _ x
    simpa [fineTranslate, Function.comp_def, Nat.cast_mul] using
      referenceCentre_translate F hg hr a V x
  · intro V _ x
    change referenceCentre F (V ∘ orientSite g.coarse (true,false,false)) x =
      referenceCentre F V (fineOrient g (true,false,false) x)
    let y := fineOrient g (true,false,false) x
    have he := read_reference_orient (j := j) hg hr (true,false,false) V x
    have hk := fineOrient_offset g hg hr (true,false,false) x
    change offsets g y = (g.L - 1 - (offsets g x).1, (offsets g x).2) at hk
    have h₁ : (offsets g y).1 < g.L := by
      simpa [offsets, Grid.width, hr] using axisFineOffset_lt g hg y 0
    have hx : (offsets g x).1 < g.L := by
      simpa [offsets, Grid.width, hr] using axisFineOffset_lt g hg x 0
    have hkor : (g.L - 1 - (offsets g y).1, (offsets g y).2) = offsets g x := by
      rw [hk]
      apply Prod.ext
      · simp
        omega
      · rfl
    unfold referenceCentre
    rw [he]
    exact (hkor ▸ referenceAverage_flipFirst g F (offsets g y) h₁
      (V ∘ patchEmbed (g.index y)))
  · intro V _ x
    change referenceCentre F (V ∘ orientSite g.coarse (false,false,true)) x =
      referenceCentre F V (fineOrient g (false,false,true) x)
    let y := fineOrient g (false,false,true) x
    have he := read_reference_orient (j := j) hg hr (false,false,true) V x
    have hk := fineOrient_offset g hg hr (false,false,true) x
    change offsets g y = ((offsets g x).2, (offsets g x).1) at hk
    have hkor : ((offsets g y).2, (offsets g y).1) = offsets g x := by
      rw [hk]
    unfold referenceCentre
    rw [he]
    exact (hkor ▸ referenceAverage_flipSwap g F (offsets g y) (V ∘ patchEmbed (g.index y)))

theorem cutCentre_close (hbox : CompactBoxRetraction.Stmt)
    {l : ℕ} (H : LocalComparisonScales g s₀ j l)
    (hg' : g'.Legal) (hr : g'.remainder = 0) (hL : g.L = g'.L)
    (hR' : g.coarse ≤ g'.coarse) {ε E : ℝ} (hsmall : ε + E < 1)
    (S : Config g.Y n → Config g.X n) (S' : Config g'.Y n → Config g'.X n)
    (href : g'.ReferenceCentres τ S') (hsame : SameComparison g n τ E l S)
    (hcross : CrossComparison g g' n τ E l S S')
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (F' : g'.X → PatchMapData j n τ B η D ηloc Bnear)
    (hclose : ∀ x, ∀ V ∈ chart (4 * τ),
      ‖((F x).F (V ∘ patchEmbed (g.index x)) : Amb n) - S V x‖ ≤ ε)
    (hclose' : ∀ x, ∀ V ∈ chart (4 * τ),
      ‖((F' x).F (V ∘ patchEmbed (g'.index x)) : Amb n) - S' V x‖ ≤ ε)
    (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) (x : g.X) :
    ‖(cutCentre F F' s₀ V x : Amb n) - S V x‖ ≤ 2 * (ε + E) := by
  classical
  unfold cutCentre
  by_cases hfree : ∀ i, FreeAxis g s₀ (g.index x) i
  · rw [ite_eq_left hfree]
    exact normalizedAvg_dist (referenceTerm g' F' (offsets g x)) (fun q => q 0)
      (V ∘ patchEmbed (g.index x)) (S V x) (ε + E) hsmall
      (fun a => cross_term_close hbox H hg' hr hL hR' S S' href hcross F' hclose'
        x hfree a V hV)
  · rw [ite_eq_right hfree]
    exact normalizedAvg_dist (localTerm F s₀ x) (fun V => V (g.index x)) V
      (S V x) (ε + E) hsmall
      (fun a => oneGrid_term_close hbox H S hsame F hclose x a V hV)

theorem referenceCentre_close (hg : g.Legal) (hr : g.remainder = 0)
    {ε : ℝ} (hε : ε < 1) (S : Config g.Y n → Config g.X n)
    (href : g.ReferenceCentres τ S)
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (hclose : ∀ x, ∀ V ∈ chart (4 * τ),
      ‖((F x).F (V ∘ patchEmbed (g.index x)) : Amb n) - S V x‖ ≤ ε)
    (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) (x : g.X) :
    ‖(referenceCentre F V x : Amb n) - S V x‖ ≤ 2 * ε :=
  normalizedAvg_dist (referenceTerm g F (offsets g x)) (fun q => q 0)
    (V ∘ patchEmbed (g.index x)) (S V x) ε hε
    (fun a => referenceTerm_close g hg hr S href F hclose V hV x a)

end SigmaModel.CompactLocalCentres

