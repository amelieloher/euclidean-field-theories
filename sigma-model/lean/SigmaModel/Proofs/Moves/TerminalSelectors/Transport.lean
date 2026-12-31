module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Clauses

/-!
# CompactTerminalSelectors: transport of the weights

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536). A match of two bond patches
(P2:L1726-1738, L1769) and a symmetry of the torus both give an isometry of the sites near the
bonds. The weights of the candidates are carried by such an isometry.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.CapSmooth

namespace SigmaModel.CompactTerminalSelectors

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-- An isometry of the sites within `M` of `A` onto the sites within `M` of `A'`. -/
structure PatchIso (A : Finset (Site R R)) (A' : Finset (Site R' R')) (M : ℕ) where
  f : Site R R → Site R' R'
  g : Site R' R' → Site R R
  gf : ∀ x ∈ neighbourhood A M, g (f x) = x
  fg : ∀ x ∈ neighbourhood A' M, f (g x) = x
  mapsA : ∀ x ∈ A, f x ∈ A'
  mapsA' : ∀ x ∈ A', g x ∈ A
  dist : ∀ x ∈ neighbourhood A M, ∀ y ∈ neighbourhood A M, siteDist (f x) (f y) = siteDist x y
  dist' : ∀ x ∈ neighbourhood A' M, ∀ y ∈ neighbourhood A' M,
    siteDist (g x) (g y) = siteDist x y
  maxDist : ∀ x ∈ neighbourhood A M, ∀ y ∈ neighbourhood A M,
    siteMaxDist (f x) (f y) = siteMaxDist x y
  maxDist' : ∀ x ∈ neighbourhood A' M, ∀ y ∈ neighbourhood A' M,
    siteMaxDist (g x) (g y) = siteMaxDist x y

theorem subset_nbhd (A : Finset (Site R R)) (t : ℕ) : A ⊆ neighbourhood A t := fun a ha =>
  MovesMixture.mem_nbhd.mpr ⟨a, ha, by simp [siteDist]⟩

namespace PatchIso

variable {A : Finset (Site R R)} {A' : Finset (Site R' R')} {M : ℕ} (Φ : PatchIso A A' M)

/-- The inverse isometry. -/
@[expose] def symm : PatchIso A' A M :=
  ⟨Φ.g, Φ.f, Φ.fg, Φ.gf, Φ.mapsA', Φ.mapsA, Φ.dist', Φ.dist, Φ.maxDist', Φ.maxDist⟩

theorem mem {t : ℕ} (ht : t ≤ M) {x : Site R R} (hx : x ∈ neighbourhood A t) :
    Φ.f x ∈ neighbourhood A' t := by
  obtain ⟨a, ha, h⟩ := MovesMixture.mem_nbhd.mp hx
  refine MovesMixture.mem_nbhd.mpr ⟨Φ.f a, Φ.mapsA a ha, ?_⟩
  rwa [Φ.dist x (nbhd_mono ht hx) a (subset_nbhd A M ha)]

theorem mem' {t : ℕ} (ht : t ≤ M) {x : Site R' R'} (hx : x ∈ neighbourhood A' t) :
    Φ.g x ∈ neighbourhood A t :=
  Φ.symm.mem ht hx

theorem mem_ball {x y : Site R R} (hx : x ∈ neighbourhood A M) (hy : y ∈ neighbourhood A M)
    (m : ℕ) : Φ.f x ∈ ball (Φ.f y) m ↔ x ∈ ball y m := by
  rw [CompactPass.mem_ball_iff, CompactPass.mem_ball_iff, Φ.maxDist y hy x hx]

/-- The sites near `A` correspond to the sites near `A'`. -/
@[expose] def nbhdEquiv {t : ℕ} (ht : t ≤ M) :
    neighbourhood A t ≃ neighbourhood A' t where
  toFun x := ⟨Φ.f x.val, Φ.mem ht x.2⟩
  invFun x := ⟨Φ.g x.val, Φ.mem' ht x.2⟩
  left_inv x := Subtype.ext (Φ.gf _ (nbhd_mono ht x.2))
  right_inv x := Subtype.ext (Φ.fg _ (nbhd_mono ht x.2))

/-- The points of `A` correspond to the points of `A'`. -/
@[expose] def setEquiv : A ≃ A' where
  toFun x := ⟨Φ.f x.val, Φ.mapsA _ x.2⟩
  invFun x := ⟨Φ.g x.val, Φ.mapsA' _ x.2⟩
  left_inv x := Subtype.ext (Φ.gf _ (subset_nbhd A M x.2))
  right_inv x := Subtype.ext (Φ.fg _ (subset_nbhd A' M x.2))

end PatchIso

/-! ### The candidates of two bonds -/

section Bond

variable {P : Par} {d : Tests} {Dsw : ℕ} {e : Bond R} {e' : Bond R'}
  (Φ : PatchIso (bondEnds e) (bondEnds e') (P.patchRad d Dsw))

theorem highRad_le_patchRad : P.highRad Dsw ≤ P.patchRad d Dsw := by
  unfold Par.highRad Par.patchRad
  omega

theorem movingRad_le_patchRad : P.movingRad Dsw ≤ P.patchRad d Dsw := by
  unfold Par.movingRad Par.patchRad
  omega

theorem switchRad_le_patchRad : Dsw + 1 ≤ P.patchRad d Dsw := by
  unfold Par.patchRad
  omega

theorem near_mem {y : Site R R} (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) :
    y ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw) :=
  nbhd_mono highRad_le_patchRad (MovesMixture.mem_nbhd.mpr hy)

theorem near_image {y : Site R R} (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) :
    ∃ a ∈ bondEnds e', siteDist (Φ.f y) a ≤ P.highRad Dsw :=
  MovesMixture.mem_nbhd.mp (Φ.mem highRad_le_patchRad (MovesMixture.mem_nbhd.mpr hy))

theorem read_image {y : Site R R} (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw)
    {x : Site R R} (hx : x ∈ P.readSet y) : Φ.f x ∈ P.readSet (Φ.f y) := by
  have hsub := readSet_subset_patch d hy
  obtain ⟨z, hz, h1⟩ := MovesMixture.mem_nbhd.mp hx
  have hz' : z ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw) :=
    hsub (P.ball_subset_readSet y le_rfl hz)
  refine MovesMixture.mem_nbhd.mpr ⟨Φ.f z, (Φ.mem_ball hz' (near_mem hy) _).mpr hz, ?_⟩
  rwa [Φ.dist x (hsub hx) z hz']

/-- The read sets of two corresponding candidates. -/
@[expose] def readEquiv {y : Site R R} (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) :
    P.readSet y ≃ P.readSet (Φ.f y) where
  toFun x := ⟨Φ.f x.val, read_image Φ hy x.2⟩
  invFun x := ⟨Φ.g x.val, by
    have h : Φ.g x.val ∈ P.readSet (Φ.g (Φ.f y)) :=
      read_image Φ.symm (near_image Φ hy) x.2
    rwa [Φ.gf y (near_mem hy)] at h⟩
  left_inv x := Subtype.ext (Φ.gf _ (readSet_subset_patch d hy x.2))
  right_inv x := Subtype.ext (Φ.fg _ (readSet_subset_patch d (near_image Φ hy) x.2))

theorem carry_readEquiv {y : Site R R} (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) :
    P.Carry y (Φ.f y) (readEquiv Φ hy) := by
  have hsub := readSet_subset_patch d hy
  refine ⟨fun a c => ?_, fun a => ?_⟩
  · change siteDist (Φ.f a.val) (Φ.f c.val) = 1 ↔ _
    rw [Φ.dist _ (hsub a.2) _ (hsub c.2)]
  · change min (siteMaxDist (Φ.f a.val) (Φ.f y)) _ = _
    rw [Φ.maxDist _ (hsub a.2) _ (near_mem hy)]

/-! ### The switch -/

theorem switchSites_image : (switchSites Dsw e).image Φ.f = switchSites Dsw e' := by
  have h := switchRad_le_patchRad (P := P) (d := d) (Dsw := Dsw)
  ext x
  rw [Finset.mem_image]
  refine ⟨?_, fun hx => ⟨Φ.g x, Φ.mem' h hx, Φ.fg x (nbhd_mono h hx)⟩⟩
  rintro ⟨a, ha, rfl⟩
  exact Φ.mem h ha

theorem image_subset_switchSites {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) :
    I.image Φ.f ⊆ switchSites Dsw e' := by
  rw [← switchSites_image Φ]
  exact Finset.image_subset_image hI

theorem switch_mem {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) {x : Site R R}
    (hx : x ∈ I) : x ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw) :=
  nbhd_mono switchRad_le_patchRad (hI hx)

theorem switchRead_image {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) {x : Site R R}
    (hx : x ∈ switchRead d I) : Φ.f x ∈ switchRead d (I.image Φ.f) := by
  have hx' := switchRead_subset_patch (P := P) d hI hx
  obtain ⟨z, hz, h1⟩ := MovesMixture.mem_nbhd.mp hx
  refine MovesMixture.mem_nbhd.mpr ⟨Φ.f z, Finset.mem_image_of_mem _ hz, ?_⟩
  rwa [Φ.dist x hx' z (switch_mem hI hz)]

theorem switchRead_preimage {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) {x : Site R' R'}
    (hx : x ∈ switchRead d (I.image Φ.f)) : Φ.g x ∈ switchRead d I := by
  have hx' := switchRead_subset_patch (P := P) d (image_subset_switchSites Φ hI) hx
  obtain ⟨z, hz, h1⟩ := MovesMixture.mem_nbhd.mp hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  refine MovesMixture.mem_nbhd.mpr ⟨w, hw, ?_⟩
  have hw' := switch_mem (P := P) (d := d) hI hw
  have h2 := Φ.dist' x hx' (Φ.f w)
    (switch_mem (image_subset_switchSites Φ hI) (Finset.mem_image_of_mem _ hw))
  rw [Φ.gf w hw'] at h2
  rwa [h2]

/-- The sites read by two corresponding switches. -/
@[expose] def switchEquiv {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) :
    switchRead d I ≃ switchRead d (I.image Φ.f) where
  toFun x := ⟨Φ.f x.val, switchRead_image Φ hI x.2⟩
  invFun x := ⟨Φ.g x.val, switchRead_preimage Φ hI x.2⟩
  left_inv x := Subtype.ext (Φ.gf _ (switchRead_subset_patch d hI x.2))
  right_inv x := Subtype.ext
    (Φ.fg _ (switchRead_subset_patch d (image_subset_switchSites Φ hI) x.2))

/-- The truncated sum at a site of the switch is carried. -/
theorem ezeroPair_iso {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) {x : Site R R}
    (hx : x ∈ I) {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ a ∈ switchSet d x, q' (Φ.f a) = q a) :
    ezeroPair d (Φ.f x) q' = ezeroPair d x q := by
  have hI' := image_subset_switchSites Φ hI
  have hfx : Φ.f x ∈ I.image Φ.f := Finset.mem_image_of_mem _ hx
  have hxM := switch_mem (P := P) (d := d) hI hx
  have hfxM := switch_mem (P := P) (d := d) hI' hfx
  have hsub : ∀ a ∈ switchSet d x, a ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw) :=
    fun a ha => switchRead_subset_patch d hI (switchSet_subset d hx ha)
  have hsub' : ∀ a ∈ switchSet d (Φ.f x),
      a ∈ neighbourhood (bondEnds e') (P.patchRad d Dsw) :=
    fun a ha => switchRead_subset_patch d hI' (switchSet_subset d hfx ha)
  have hmap : ∀ a ∈ switchSet d x, Φ.f a ∈ switchSet d (Φ.f x) := fun a ha => by
    obtain ⟨c, hc, h⟩ := MovesMixture.mem_nbhd.mp ha
    rw [Finset.mem_singleton] at hc
    subst hc
    refine MovesMixture.mem_nbhd.mpr ⟨_, Finset.mem_singleton_self _, ?_⟩
    rwa [Φ.dist a (hsub a ha) c hxM]
  have hinv : ∀ a ∈ switchSet d (Φ.f x), Φ.g a ∈ switchSet d x := fun a ha => by
    obtain ⟨c, hc, h⟩ := MovesMixture.mem_nbhd.mp ha
    rw [Finset.mem_singleton] at hc
    subst hc
    refine MovesMixture.mem_nbhd.mpr ⟨_, Finset.mem_singleton_self _, ?_⟩
    have h2 := Φ.dist' a (hsub' a ha) _ hfxM
    rw [Φ.gf x hxM] at h2
    rwa [h2]
  have hsum : ∀ (G : Site R R → ℝ) (G' : Site R' R' → ℝ),
      (∀ a ∈ switchSet d x, G' (Φ.f a) = G a) →
      ∑ a ∈ switchSet d (Φ.f x), G' a = ∑ a ∈ switchSet d x, G a := fun G G' h =>
    (Finset.sum_bij' (fun a _ => Φ.f a) (fun a _ => Φ.g a) hmap hinv
      (fun a ha => Φ.gf a (hsub a ha)) (fun a ha => Φ.fg a (hsub' a ha))
      fun a ha => (h a ha).symm).symm
  unfold ezeroPair Par.pairSum
  refine congrArg (· / 2) (hsum _ _ fun a ha => hsum _ _ fun c hc => ?_)
  rw [Φ.dist a (hsub a ha) c (hsub c hc)]
  dsimp only
  rw [hq a ha, hq c hc]
  unfold ezeroTerm
  rw [Φ.dist x hxM a (hsub a ha), Φ.dist x hxM c (hsub c hc)]

variable (hn : 3 ≤ n) (base : Sph n)

theorem switchWeight_iso {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ x ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw), q' (Φ.f x) = q x)
    (hn0 : 0 < n) :
    switchWeight w d base (I.image Φ.f) q' = switchWeight w d base I q := by
  unfold switchWeight
  refine testWeight_comap hn0 hw hw1 (isClosed_switchTest d base I) (switchEquiv Φ hI)
    (fun a => hq _ (switchRead_subset_patch d hI a.2)) fun p => ?_
  have key : ∀ x ∈ I,
      ezeroPair d (Φ.f x) (lift (switchRead d (I.image Φ.f)) base p) =
        ezeroPair d x (lift (switchRead d I) base (p ∘ switchEquiv Φ hI)) := fun x hx => by
    refine ezeroPair_iso Φ hI hx fun a ha => ?_
    have ha' := switchSet_subset d hx ha
    rw [lift_mem ⟨a, ha'⟩, lift_mem ⟨Φ.f a, switchRead_image Φ hI ha'⟩]
    rfl
  change (∀ x ∈ I.image Φ.f, ezeroPair d x (lift _ base p) ≤ 7 / 2 * d.T) ↔
    ∀ x ∈ I, ezeroPair d x (lift _ base (p ∘ switchEquiv Φ hI)) ≤ 7 / 2 * d.T
  rw [Finset.forall_mem_image]
  exact forall₂_congr fun x hx => by rw [key x hx]

/-! ### The weight of a candidate -/

variable (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ)
  (Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ)

/-- The computed increments about `y` and about its image agree on corresponding fields. -/
@[expose] def IncrementsMatch (y : Site R R) : Prop :=
  ∀ (high : Bool) (z : Sph n) (q : Config (Site R R) n) (q' : Config (Site R' R') n),
    (∀ x ∈ P.readSet y, q' (Φ.f x) = q x) →
    (∀ a ∈ P.readSet y, ∀ c ∈ P.readSet y, siteDist a c = 1 →
      ‖(q a : Amb n) - q c‖ ≤ d.τ / 24) →
    ∀ t : ℝ, t = P.h ∨ t = -P.h ∨ t = 0 →
      Δ' (ball (Φ.f y) P.k) q' (P.phi hn high (Φ.f y) z t q') =
        Δ (ball y P.k) q (P.phi hn high y z t q)

theorem dirWeight_iso (hP : P.Radii) (high : Bool) {y : Site R R}
    (hR : IsClosed (testSet P hn d Δ high y)) (hw : 0 < P.w) (hw1 : P.w ≤ 1)
    (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw)
    (hinc : IncrementsMatch Φ hn Δ Δ' y) {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ x ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw), q' (Φ.f x) = q x) (z : Sph n) :
    dirWeight P hn d Δ' high (Φ.f y) q' z = dirWeight P hn d Δ high y q z := by
  have hn0 : 0 < n := by omega
  have hsub := readSet_subset_patch d hy
  have hc := carry_readEquiv Φ hy
  unfold dirWeight
  refine testWeight_comap hn0 hw hw1 hR (readEquiv Φ hy)
    (fun a => hq _ (hsub a.2)) fun p => ?_
  set p₀ := lift (P.readSet y) z (p ∘ readEquiv Φ hy) with hp₀
  set p₁ := lift (P.readSet (Φ.f y)) z p with hp₁
  have h01 : ∀ a : P.readSet y, p₁ (readEquiv Φ hy a).val = p₀ a.val := fun a => by
    rw [hp₀, hp₁, lift_mem, lift_mem]
    rfl
  have h01' : ∀ x ∈ P.readSet y, p₁ (Φ.f x) = p₀ x := fun x hx => h01 ⟨x, hx⟩
  have h10 : ∀ a : P.readSet (Φ.f y), p₀ ((readEquiv Φ hy).symm a).val = p₁ a.val := fun a => by
    rw [← h01, Equiv.apply_symm_apply]
  change P.Good hn d Δ' high (Φ.f y) p₁ z ↔ P.Good hn d Δ high y p₀ z
  constructor
  · intro hg
    refine hc.symm.good hP h10 (fun hch t ht => ?_) hg
    refine (hinc high z p₀ p₁ h01' (fun a ha c hc' hac => ?_) t ht).symm
    have k := hch _ (readEquiv Φ hy ⟨a, ha⟩).2 _ (readEquiv Φ hy ⟨c, hc'⟩).2
      ((hc.adj ⟨a, ha⟩ ⟨c, hc'⟩).mpr hac)
    rwa [h01, h01] at k
  · intro hg
    exact hc.good hP h01 (fun hch t ht => hinc high z p₀ p₁ h01' hch t ht) hg

theorem candWeight_iso (hP : P.Radii) (high : Bool) {y : Site R R}
    (hR : IsClosed (testSet P hn d Δ high y)) (hw : 0 < P.w) (hw1 : P.w ≤ 1)
    (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw)
    (hinc : IncrementsMatch Φ hn Δ Δ' y) {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e)
    {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ x ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw), q' (Φ.f x) = q x) (z : Sph n) :
    candWeight P hn d Δ' base high (Φ.f y) (I.image Φ.f) q' z =
      candWeight P hn d Δ base high y I q z := by
  unfold candWeight
  rw [dirWeight_iso Φ hn Δ Δ' hP high hR hw hw1 hy hinc hq z,
    switchWeight_iso Φ base hI hw hw1 hq (by omega)]

end Bond

end SigmaModel.CompactTerminalSelectors
