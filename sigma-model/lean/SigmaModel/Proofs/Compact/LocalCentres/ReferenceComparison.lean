module

public import SigmaModel.Proofs.Compact.LocalCentres.RefOrientation
public import SigmaModel.Proofs.Compact.LocalCentres.PatchFamily
public import SigmaModel.Proofs.Compact.LocalCentres.Average

/-!
# Common reference patch (P2:L1078–1082)

All reference evaluations are performed at one central block, with all
eight oriented offsets and fields.
-/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactLocalCentres

variable (g : Grid) {n j : ℕ} {τ B η D ηloc Bnear : ℝ}

@[expose] def offsets (x : g.X) : ℕ × ℕ :=
  (axisFineOffset g x 0, axisFineOffset g x 1)

@[expose] def referenceSite (k : ℕ × ℕ) : g.X :=
  fineOfBlock g (centralBlock g) ![k.1, k.2]

theorem referenceSite_index (hg : g.Legal) (hr : g.remainder = 0) (k : ℕ × ℕ)
    (h₁ : k.1 < g.L) (h₂ : k.2 < g.L) :
    g.index (referenceSite g k) = centralBlock g := by
  apply fineOfBlock_index g hg
  intro i
  fin_cases i <;> simp [Grid.width, hr, h₁, h₂]

theorem referenceSite_offsets (hg : g.Legal) (hr : g.remainder = 0) (k : ℕ × ℕ)
    (h₁ : k.1 < g.L) (h₂ : k.2 < g.L) :
    offsets g (referenceSite g k) = k := by
  have h (i : Fin 2) := fineOfBlock_offset g hg (centralBlock g) ![k.1,k.2]
    (fun i => by fin_cases i <;> simp [Grid.width, hr, h₁, h₂]) i
  exact Prod.ext (h 0) (h 1)

@[expose] def referenceTerm (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (a : Orientation) (q : Config (Patch j) n) : Sph n :=
  (F (referenceSite g (orientOffset g.L a k))).F
    (q ∘ (orientSite (2 * j + 1) a).symm)

@[expose] noncomputable def referenceAverage
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (q : Config (Patch j) n) : Sph n :=
  normalizedAvg (referenceTerm g F k) (fun q => q 0) q

private theorem referenceTerm_flipFirst
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (hk : k.1 < g.L) (a : Orientation) (q : Config (Patch j) n) :
    referenceTerm g F (g.L - 1 - k.1, k.2) a
      (q ∘ orientSite (2 * j + 1) (true,false,false)) =
      referenceTerm g F k (flipFirst a) q := by
  unfold referenceTerm
  rw [orientOffset_flipFirst g.L a k hk, orientSite_flipFirst]
  congr 1

private theorem referenceTerm_flipSecond
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (hk : k.2 < g.L) (a : Orientation) (q : Config (Patch j) n) :
    referenceTerm g F (k.1, g.L - 1 - k.2) a
      (q ∘ orientSite (2 * j + 1) (false,true,false)) =
      referenceTerm g F k (flipSecond a) q := by
  unfold referenceTerm
  rw [orientOffset_flipSecond g.L a k hk, orientSite_flipSecond]
  congr 1

private theorem referenceTerm_flipSwap
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (a : Orientation) (q : Config (Patch j) n) :
    referenceTerm g F (k.2, k.1) a (q ∘ orientSite (2 * j + 1) (false,false,true)) =
      referenceTerm g F k (flipSwap a) q := by
  unfold referenceTerm
  rw [orientOffset_flipSwap g.L a k, orientSite_flipSwap]
  congr 1

theorem referenceAverage_flipFirst
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (hk : k.1 < g.L) (q : Config (Patch j) n) :
    referenceAverage g F (g.L - 1 - k.1, k.2)
      (q ∘ orientSite (2 * j + 1) (true,false,false)) = referenceAverage g F k q := by
  classical
  unfold referenceAverage normalizedAvg
  have he : averageSpin (referenceTerm g F (g.L - 1 - k.1, k.2))
      (q ∘ orientSite (2 * j + 1) (true,false,false)) =
      averageSpin (referenceTerm g F k) q := by
    unfold averageSpin
    congr 1
    exact Fintype.sum_equiv flipFirstEquiv _ _ (fun a => by
      rw [referenceTerm_flipFirst g F k hk]; rfl)
  have h₀ : (q ∘ orientSite (2 * j + 1) (true,false,false)) 0 = q 0 := by
    rw [Function.comp_apply, orientSite_zero]
  by_cases hz : averageSpin (referenceTerm g F k) q = 0
  · rw [dite_eq_right (not_not_intro (he.symm ▸ hz)), dite_eq_right (not_not_intro hz)]
    exact h₀
  · rw [dite_eq_left (he.symm ▸ hz), dite_eq_left hz]
    apply Subtype.ext
    exact congrArg hat he

theorem referenceAverage_flipSecond
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (hk : k.2 < g.L) (q : Config (Patch j) n) :
    referenceAverage g F (k.1, g.L - 1 - k.2)
      (q ∘ orientSite (2 * j + 1) (false,true,false)) = referenceAverage g F k q := by
  classical
  unfold referenceAverage normalizedAvg
  have he : averageSpin (referenceTerm g F (k.1, g.L - 1 - k.2))
      (q ∘ orientSite (2 * j + 1) (false,true,false)) =
      averageSpin (referenceTerm g F k) q := by
    unfold averageSpin
    congr 1
    exact Fintype.sum_equiv flipSecondEquiv _ _ (fun a => by
      rw [referenceTerm_flipSecond g F k hk]; rfl)
  have h₀ : (q ∘ orientSite (2 * j + 1) (false,true,false)) 0 = q 0 := by
    rw [Function.comp_apply, orientSite_zero]
  by_cases hz : averageSpin (referenceTerm g F k) q = 0
  · rw [dite_eq_right (not_not_intro (he.symm ▸ hz)), dite_eq_right (not_not_intro hz)]
    exact h₀
  · rw [dite_eq_left (he.symm ▸ hz), dite_eq_left hz]
    apply Subtype.ext
    exact congrArg hat he

theorem referenceAverage_flipSwap
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (k : ℕ × ℕ) (q : Config (Patch j) n) :
    referenceAverage g F (k.2, k.1)
      (q ∘ orientSite (2 * j + 1) (false,false,true)) = referenceAverage g F k q := by
  classical
  unfold referenceAverage normalizedAvg
  have he : averageSpin (referenceTerm g F (k.2, k.1))
      (q ∘ orientSite (2 * j + 1) (false,false,true)) =
      averageSpin (referenceTerm g F k) q := by
    unfold averageSpin
    congr 1
    exact Fintype.sum_equiv flipSwapEquiv _ _ (fun a => by rw [referenceTerm_flipSwap g F k]; rfl)
  have h₀ : (q ∘ orientSite (2 * j + 1) (false,false,true)) 0 = q 0 := by
    rw [Function.comp_apply, orientSite_zero]
  by_cases hz : averageSpin (referenceTerm g F k) q = 0
  · rw [dite_eq_right (not_not_intro (he.symm ▸ hz)), dite_eq_right (not_not_intro hz)]
    exact h₀
  · rw [dite_eq_left (he.symm ▸ hz), dite_eq_left hz]
    apply Subtype.ext
    exact congrArg hat he

/-- The forward regular-grid transformation from the original spin to the
oriented common position. -/
@[expose] def refShift (x : g.X) (a : Orientation) : g.Y :=
  centralBlock g - orientSite g.coarse a (g.index x)

@[expose] def refCoarseMove (x : g.X) (a : Orientation) : g.Y ≃ g.Y :=
  (orientSite g.coarse a).trans (Equiv.addRight (refShift g x a))

@[expose] def refFineMove (x : g.X) (a : Orientation) : g.X ≃ g.X :=
  (fineOrient g a).trans (fineTranslate g (refShift g x a))

theorem refFineMove_site (hg : g.Legal) (hr : g.remainder = 0)
    (x : g.X) (a : Orientation) :
    refFineMove g x a x = referenceSite g (orientOffset g.L a (offsets g x)) := by
  have hy : g.index (refFineMove g x a x) = centralBlock g := by
    simp only [refFineMove, Equiv.trans_apply, fineTranslate_index g hg hr,
      fineOrient_index g hg hr, refShift]
    abel
  have hoff (i : Fin 2) :
      axisFineOffset g (refFineMove g x a x) i =
        ![(orientOffset g.L a (offsets g x)).1, (orientOffset g.L a (offsets g x)).2] i := by
    simp only [refFineMove, Equiv.trans_apply, fineTranslate_offset g hg hr]
    fin_cases i
    · exact congrArg Prod.fst (fineOrient_offset g hg hr a x)
    · exact congrArg Prod.snd (fineOrient_offset g hg hr a x)
  unfold referenceSite
  rw [← fineOfBlock_original g hg (refFineMove g x a x), hy, funext hoff]

theorem refCoarseMove_read (x : g.X) (a : Orientation) (p : Patch j) :
    refCoarseMove g x a (patchEmbed (g.index x) p) =
      patchEmbed (centralBlock g) (orientSite (2 * j + 1) a p) := by
  change orientSite g.coarse a (patchEmbed _ p) + refShift g x a = _
  rw [patchEmbed, orientSite_add, orientSite_reducePatch, patchEmbed]
  unfold refShift
  abel

theorem refCoarseMove_dist (x : g.X) (a : Orientation) (y z : g.Y) :
    siteDist (refCoarseMove g x a y) (refCoarseMove g x a z) = siteDist y z := by
  change siteDist (orientSite g.coarse a y + refShift g x a)
    (orientSite g.coarse a z + refShift g x a) = _
  rw [show ∀ (u v t : g.Y), siteDist (u+t) (v+t) = siteDist u v by
    intro u v t; simp [siteDist, add_sub_add_right_eq_sub], orientSite_dist]

theorem refCoarseMove_inv_chart (x : g.X) (a : Orientation)
    {τ' : ℝ} (V : Config g.Y n) (hV : V ∈ chart τ') :
    V ∘ (refCoarseMove g x a).symm ∈ chart τ' := by
  apply chart_pullback_of_adjacent _ _ V hV
  intro y i
  rw [← refCoarseMove_dist g x a, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact dist_step_le (y,i)

theorem referenceTerm_close (hg : g.Legal) (hr : g.remainder = 0)
    (S : Config g.Y n → Config g.X n) (hS : g.ReferenceCentres τ S)
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear) {ε : ℝ}
    (hclose : ∀ x, ∀ V ∈ chart (4 * τ),
      ‖((F x).F (V ∘ patchEmbed (j := j) (g.index x)) : Amb n) - S V x‖ ≤ ε)
    (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) (x : g.X) (a : Orientation) :
    ‖(referenceTerm g F (offsets g x) a (V ∘ patchEmbed (g.index x)) : Amb n) - S V x‖ ≤ ε := by
  let y := refFineMove g x a x
  let W := V ∘ (refCoarseMove g x a).symm
  have hW := refCoarseMove_inv_chart g x a V hV
  have hWS : W ∘ refCoarseMove g x a = V := by funext x; simp [W]
  have hWy : S W y = S V x := by
    have h := referenceCentres_orient g S hS a
      (W ∘ Equiv.addRight (refShift g x a))
      (chart_translated g (refShift g x a) W hW)
    rw [referenceCentres_translate g S hS _ W hW] at h
    have he : (W ∘ Equiv.addRight (refShift g x a)) ∘ orientSite g.coarse a =
        W ∘ refCoarseMove g x a := rfl
    rw [he, hWS] at h
    exact (congrFun h x).symm
  have hidx : g.index y = centralBlock g := by
    simp only [y, refFineMove_site g hg hr]
    apply referenceSite_index g hg hr
    all_goals
      have hk₁ : (offsets g x).1 < g.L := by
        simpa [offsets, Grid.width, hr] using axisFineOffset_lt g hg x 0
      have hk₂ : (offsets g x).2 < g.L := by
        simpa [offsets, Grid.width, hr] using axisFineOffset_lt g hg x 1
    · exact (orientOffset_lt _ a _ hk₁ hk₂).1
    · exact (orientOffset_lt _ a _ hk₁ hk₂).2
  have he : W ∘ patchEmbed (j := j) (g.index y) =
      (V ∘ patchEmbed (g.index x)) ∘ (orientSite (2 * j + 1) a).symm := by
    rw [hidx]
    funext p
    unfold W Function.comp
    congr 1
    apply (refCoarseMove g x a).injective
    rw [Equiv.apply_symm_apply, refCoarseMove_read, Equiv.apply_symm_apply]
  have h := hclose y W hW
  rw [hWy, he] at h
  simpa [referenceTerm, y, refFineMove_site g hg hr] using h

end SigmaModel.CompactLocalCentres



