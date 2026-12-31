module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Transport
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureMatch

/-!
# CompactTerminalSelectors: matches and symmetries of the selectors

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536). A match of two bond patches
and a symmetry of the torus carry the isometry of the sites near the bonds, the computed increments
and therefore the selectors (P2:L1726-1738, L1769).
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.CapSmooth

namespace SigmaModel.CompactTerminalSelectors

variable {R R' n : ℕ} [NeZero R] [NeZero R']

/-! ### The isometry of a match -/

omit [NeZero R] in
theorem siteDist_bondEnds (hR : 3 ≤ R) {e : Bond R} {a b : Site R R} (ha : a ∈ bondEnds e)
    (hb : b ∈ bondEnds e) : siteDist a b ≤ 1 := by
  have h1 : siteDist e.1 e.tip = 1 := siteDist_ends hR e
  have h0 : ∀ x : Site R R, siteDist x x = 0 := fun x => by simp [siteDist]
  unfold bondEnds at ha hb
  rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [h0]; omega
  · omega
  · rw [MovesMixture.siteDist_comm']; omega
  · rw [h0]; omega

theorem exists_patchIso_match {e : Bond R} {e' : Bond R'} {s M : ℕ}
    (m : Match (bondEnds e) (bondEnds e') s) (hs : 10 * M + 2 ≤ s) (hR : 8 * M + 4 < R)
    (hR3 : 3 ≤ R) : ∃ Φ : PatchIso (bondEnds e) (bondEnds e') M,
      (∀ x : neighbourhood (bondEnds e) s, Φ.f x.val = (m.equiv x).val) ∧
        ∀ x : neighbourhood (bondEnds e) s, Φ.g (m.equiv x).val = x.val := by
  classical
  have hRR := MovesMixture.match_sides m
  set f : Site R R → Site R' R' := fun x =>
    if h : x ∈ neighbourhood (bondEnds e) s then (m.equiv ⟨x, h⟩).val else e'.1 with hfdef
  set g : Site R' R' → Site R R := fun x =>
    if h : x ∈ neighbourhood (bondEnds e') s then (m.equiv.symm ⟨x, h⟩).val else e.1 with hgdef
  have hf : ∀ x : neighbourhood (bondEnds e) s, f x.val = (m.equiv x).val := fun x => by
    rw [hfdef]
    exact dite_eq_left x.2
  have hg : ∀ x : neighbourhood (bondEnds e) s, g (m.equiv x).val = x.val := fun x => by
    rw [hgdef]
    refine (dite_eq_left (m.equiv x).2).trans ?_
    rw [Subtype.coe_eta, Equiv.symm_apply_apply]
  have key : ∀ T : ℕ, 5 * T + 2 ≤ s → 4 * T + 2 < R →
      ∀ x ∈ neighbourhood (bondEnds e) T, ∀ y ∈ neighbourhood (bondEnds e) T,
        siteDist (f y) (f x) = siteDist y x ∧ siteMaxDist (f y) (f x) = siteMaxDist y x := by
    intro T hT hTR x hx y hy
    have hxs := nbhd_mono (by omega : T ≤ s) hx
    have hys := nbhd_mono (by omega : T ≤ s) hy
    have hk : siteMaxDist y x ≤ 2 * T + 1 := by
      obtain ⟨a, ha, h1⟩ := MovesMixture.mem_nbhd.mp hx
      obtain ⟨b, hb, h2⟩ := MovesMixture.mem_nbhd.mp hy
      refine (MovesMixture.siteMaxDist_le_siteDist _ _).trans ?_
      have h3 := Bg.PathGeometry.dist_triangle y b x
      have h4 := Bg.PathGeometry.dist_triangle b a x
      have h5 := siteDist_bondEnds hR3 hb ha
      rw [MovesMixture.siteDist_comm' x a] at h1
      omega
    obtain ⟨h1, h2⟩ := MovesMixture.match_sub m ⟨x, hxs⟩ ⟨y, hys⟩ hx hk (by omega)
    rw [← hf ⟨x, hxs⟩, ← hf ⟨y, hys⟩] at h1 h2
    dsimp only at h1 h2
    have hd : (y.1 - x.1).valMinAbs.natAbs ≤ 2 * T + 1 ∧
        (y.2 - x.2).valMinAbs.natAbs ≤ 2 * T + 1 := by
      unfold siteMaxDist at hk
      omega
    have e1 : ((f y).1 - (f x).1).valMinAbs.natAbs = (y.1 - x.1).valMinAbs.natAbs := by
      rw [h1, MovesMixture.valMinAbs_cast_of_small
          (by rw [MovesMixture.natAbs_sign_mul (m.sign_ok 0)]; omega),
        MovesMixture.natAbs_sign_mul (m.sign_ok 0)]
    have e2 : ((f y).2 - (f x).2).valMinAbs.natAbs = (y.2 - x.2).valMinAbs.natAbs := by
      rw [h2, MovesMixture.valMinAbs_cast_of_small
          (by rw [MovesMixture.natAbs_sign_mul (m.sign_ok 1)]; omega),
        MovesMixture.natAbs_sign_mul (m.sign_ok 1)]
    unfold siteDist siteMaxDist
    exact ⟨by rw [e1, e2], by rw [e1, e2]⟩
  have hsur : ∀ x' ∈ neighbourhood (bondEnds e') M,
      ∃ y : neighbourhood (bondEnds e) s, y.val ∈ neighbourhood (bondEnds e) M ∧
        (m.equiv y).val = x' := by
    intro x' hx'
    obtain ⟨a', ha', h1⟩ := MovesMixture.mem_nbhd.mp hx'
    have ha's : a' ∈ neighbourhood (bondEnds e') s := subset_nbhd _ _ ha'
    set a := m.equiv.symm ⟨a', ha's⟩ with hadef
    have hma : (m.equiv a).val = a' := by rw [hadef, Equiv.apply_symm_apply]
    have haA : a.val ∈ bondEnds e := (m.changed a).mpr (by rw [hma]; exact ha')
    obtain ⟨y, hy, hmy⟩ := MovesMixture.match_exists m a (r := 0) (k := M) (z := x')
      (subset_nbhd _ _ haA) (by omega) (by omega)
      (by rw [hma]; exact (MovesMixture.siteMaxDist_le_siteDist _ _).trans h1)
    have hy2 : y.val ∈ neighbourhood (bondEnds e) (2 * M) := by
      refine MovesMixture.mem_nbhd.mpr ⟨a.val, haA, ?_⟩
      have := MovesMixture.siteDist_le_two_mul y.val a.val
      omega
    have h2 := (key (2 * M) (by omega) (by omega) a.val (subset_nbhd _ _ haA) y.val hy2).1
    rw [hf y, hf a, hmy, hma] at h2
    exact ⟨y, MovesMixture.mem_nbhd.mpr ⟨a.val, haA, h2 ▸ h1⟩, hmy⟩
  have hfs : ∀ x ∈ neighbourhood (bondEnds e) M, g (f x) = x := fun x hx => by
    have hxs := nbhd_mono (by omega : M ≤ s) hx
    rw [hf ⟨x, hxs⟩, hg]
  have hgs : ∀ x' ∈ neighbourhood (bondEnds e') M,
      g x' ∈ neighbourhood (bondEnds e) M ∧ f (g x') = x' := fun x' hx' => by
    obtain ⟨y, hy, rfl⟩ := hsur x' hx'
    rw [hg y]
    exact ⟨hy, hf y⟩
  have hback : ∀ x ∈ neighbourhood (bondEnds e') M, ∀ y ∈ neighbourhood (bondEnds e') M,
      siteDist (g y) (g x) = siteDist y x ∧ siteMaxDist (g y) (g x) = siteMaxDist y x := by
    intro x hx y hy
    have h := key M (by omega) (by omega) (g x) (hgs x hx).1 (g y) (hgs y hy).1
    rw [(hgs x hx).2, (hgs y hy).2] at h
    exact ⟨h.1.symm, h.2.symm⟩
  refine ⟨⟨f, g, hfs, fun x hx => (hgs x hx).2, fun a ha => ?_, fun a' ha' => ?_,
    fun x hx y hy => (key M (by omega) (by omega) y hy x hx).1,
    fun x hx y hy => (hback y hy x hx).1,
    fun x hx y hy => (key M (by omega) (by omega) y hy x hx).2,
    fun x hx y hy => (hback y hy x hx).2⟩, hf, hg⟩
  · have has : a ∈ neighbourhood (bondEnds e) s := subset_nbhd _ _ ha
    rw [hf ⟨a, has⟩]
    exact (m.changed ⟨a, has⟩).mp ha
  · have ha's : a' ∈ neighbourhood (bondEnds e') s := subset_nbhd _ _ ha'
    have hga : g a' = (m.equiv.symm ⟨a', ha's⟩).val := by
      rw [hgdef]
      exact dite_eq_left ha's
    rw [hga]
    refine (m.changed _).mpr ?_
    rw [Equiv.apply_symm_apply]
    exact ha'

/-! ### The isometry of a torus symmetry -/

/-- The isometry given by a symmetry of the torus. -/
@[expose] def torusIso {σ : Site R R ≃ Site R R} (h : TorusSymmetry σ)
    {A A' : Finset (Site R R)} (hA : A' = A.map σ.toEmbedding) (M : ℕ) : PatchIso A A' M where
  f := σ
  g := σ.symm
  gf x _ := σ.symm_apply_apply x
  fg x _ := σ.apply_symm_apply x
  mapsA x hx := hA ▸ Finset.mem_map_of_mem _ hx
  mapsA' x hx := Finset.mem_map_equiv.mp (hA ▸ hx)
  dist x _ y _ := MovesMixture.torusSymmetry_siteDist h x y
  dist' x _ y _ := by
    conv_rhs => rw [← σ.apply_symm_apply x, ← σ.apply_symm_apply y]
    rw [MovesMixture.torusSymmetry_siteDist h]
  maxDist x _ y _ := MovesMixture.torusSymmetry_siteMaxDist h x y
  maxDist' x _ y _ := by
    conv_rhs => rw [← σ.apply_symm_apply x, ← σ.apply_symm_apply y]
    rw [MovesMixture.torusSymmetry_siteMaxDist h]

/-! ### The computed increments -/

theorem eta_iso {A : Finset (Site R R)} {A' : Finset (Site R' R')} {M : ℕ}
    (Φ : PatchIso A A' M) (P : Par) (high : Bool) {y x : Site R R}
    (hy : y ∈ neighbourhood A M) (hx : x ∈ neighbourhood A M) :
    P.eta high (Φ.f y) (Φ.f x) = P.eta high y x := by
  unfold Par.eta
  rw [Φ.maxDist x hx y hy]

theorem val_near {N : ℕ} [NeZero N] {c x : ZMod N} {T r s : ℕ}
    (h : (x - c).valMinAbs.natAbs ≤ T) (h1 : s + 1 ≤ c.val) (h2 : c.val + s + 2 ≤ N)
    (hT : T + r ≤ s) : r + 1 ≤ x.val ∧ x.val + r + 2 ≤ N := by
  have h0 : (0 : ℤ) ≤ c.val + (x - c).valMinAbs := by omega
  have hlt : (c.val : ℤ) + (x - c).valMinAbs < N := by omega
  have hx : (((c.val : ℤ) + (x - c).valMinAbs : ℤ) : ZMod N) = x := by
    push_cast [ZMod.coe_valMinAbs]
    rw [ZMod.natCast_zmod_val]
    ring
  have h3 := ZMod.val_intCast (n := N) ((c.val : ℤ) + (x - c).valMinAbs)
  rw [hx, Int.emod_eq_of_lt h0 hlt] at h3
  omega

theorem val_near_site {N : ℕ} [NeZero N] {c x : Site N N} {T r s : ℕ} (h : siteDist x c ≤ T)
    (hT : T + r ≤ s) (j : Fin 2) (h1 : s + 1 ≤ ![c.1.val, c.2.val] j)
    (h2 : ![c.1.val, c.2.val] j + s + 2 ≤ N) :
    r + 1 ≤ ![x.1.val, x.2.val] j ∧ ![x.1.val, x.2.val] j + r + 2 ≤ N := by
  unfold siteDist at h
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at h1 h2 ⊢
    exact val_near (T := T) (by omega) h1 h2 hT
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2 ⊢
    exact val_near (T := T) (by omega) h1 h2 hT

section

variable {P : Par} {d : Tests} {Dsw : ℕ} {e : Bond R} {e' : Bond R'}
  {U : Config (Site R R) n → ℝ}
  {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
  {Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ}
  {C CG c agr : ℝ} {k : ℕ} (S : Setup P d U Δ C CG c agr k)

include S in
theorem abs_step {t : ℝ} (ht : t = P.h ∨ t = -P.h ∨ t = 0) : |t| ≤ d.τ / 48 := by
  have h := S.h_abs
  rcases ht with rfl | rfl | rfl
  · exact h
  · rwa [abs_neg]
  · rw [abs_zero]
    have := S.tau_pos
    linarith

theorem image_chords (Φ : PatchIso (bondEnds e) (bondEnds e') (P.patchRad d Dsw))
    {y : Site R R} (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw)
    {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ x ∈ P.readSet y, q' (Φ.f x) = q x)
    (hch : ∀ a ∈ P.readSet y, ∀ c ∈ P.readSet y, siteDist a c = 1 →
      ‖(q a : Amb n) - q c‖ ≤ d.τ / 24) :
    ∀ a ∈ P.readSet (Φ.f y), ∀ c ∈ P.readSet (Φ.f y), siteDist a c = 1 →
      ‖(q' a : Amb n) - q' c‖ ≤ d.τ / 24 := by
  intro a ha c hc hac
  set b := (readEquiv Φ hy).symm ⟨a, ha⟩ with hb
  set b' := (readEquiv Φ hy).symm ⟨c, hc⟩ with hb'
  have h1 : Φ.f b.val = a :=
    congrArg Subtype.val ((readEquiv Φ hy).apply_symm_apply ⟨a, ha⟩)
  have h2 : Φ.f b'.val = c :=
    congrArg Subtype.val ((readEquiv Φ hy).apply_symm_apply ⟨c, hc⟩)
  have h3 : siteDist b.val b'.val = 1 := by
    refine ((carry_readEquiv Φ hy).adj b b').mp ?_
    change siteDist (Φ.f b.val) (Φ.f b'.val) = 1
    rwa [h1, h2]
  have h4 := hch _ b.2 _ b'.2 h3
  rwa [← hq _ b.2, ← hq _ b'.2, h1, h2] at h4

include S in
theorem incrementsMatch_of_match {s : ℕ} (m : Match (bondEnds e) (bondEnds e') s)
    (Φ : PatchIso (bondEnds e) (bondEnds e') (P.patchRad d Dsw))
    (hf : ∀ x : neighbourhood (bondEnds e) s, Φ.f x.val = (m.equiv x).val)
    (hs : 2 * P.patchRad d Dsw ≤ s) {same : Bool} (hm : m.sameGrid = same)
    (hagree : IncrementsAgree d.τ P.k P.r same Δ Δ') {y : Site R R}
    (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) :
    IncrementsMatch Φ S.dim Δ Δ' y := by
  intro high z q q' hq hch t ht
  have hsub := readSet_subset_patch d hy
  have hcore : neighbourhood (ball y P.k) P.r ⊆ P.readSet y := core_subset_readSet P y
  have hyM := near_mem (P := P) (d := d) hy
  have hbM : ball y P.k ⊆ neighbourhood (bondEnds e) (P.patchRad d Dsw) := fun x hx =>
    hsub (P.ball_subset_readSet y (by omega) hx)
  set T := P.highRad Dsw + 2 * P.k with hTdef
  have hT : T + P.r ≤ s := by
    have : T + P.r ≤ P.patchRad d Dsw := by
      rw [hTdef]
      unfold Par.highRad Par.patchRad
      omega
    omega
  have hball : ∀ x ∈ ball y P.k, ∃ a ∈ bondEnds e, siteDist x a ≤ T := by
    intro x hx
    obtain ⟨a, ha, h1⟩ := hy
    refine ⟨a, ha, ?_⟩
    rw [CompactPass.mem_ball_iff] at hx
    have h2 := MovesMixture.siteDist_le_two_mul y x
    have h3 := Bg.PathGeometry.dist_triangle x y a
    rw [MovesMixture.siteDist_comm' x y] at h3
    omega
  have hmap : ∀ x ∈ neighbourhood (ball y P.k) P.r,
      Φ.f x ∈ neighbourhood (ball (Φ.f y) P.k) P.r := by
    intro x hx
    obtain ⟨w, hw, h1⟩ := MovesMixture.mem_nbhd.mp hx
    refine MovesMixture.mem_nbhd.mpr ⟨Φ.f w, (Φ.mem_ball (hbM hw) hyM _).mpr hw, ?_⟩
    rwa [Φ.dist x (hsub (hcore hx)) w (hbM hw)]
  have hsub' := readSet_subset_patch d (near_image Φ hy)
  have hcore' : neighbourhood (ball (Φ.f y) P.k) P.r ⊆ P.readSet (Φ.f y) :=
    core_subset_readSet P _
  have hinv : ∀ x ∈ neighbourhood (ball (Φ.f y) P.k) P.r,
      Φ.g x ∈ neighbourhood (ball y P.k) P.r := by
    intro x hx
    obtain ⟨w, hw, h1⟩ := MovesMixture.mem_nbhd.mp hx
    have hwM : w ∈ neighbourhood (bondEnds e') (P.patchRad d Dsw) :=
      hsub' (P.ball_subset_readSet _ (by omega) hw)
    have hxM := hsub' (hcore' hx)
    refine MovesMixture.mem_nbhd.mpr ⟨Φ.g w, ?_, ?_⟩
    · have h2 := (Φ.symm.mem_ball hwM (near_mem (near_image Φ hy)) P.k).mpr hw
      change Φ.g w ∈ ball (Φ.g (Φ.f y)) P.k at h2
      rwa [Φ.gf y hyM] at h2
    · rwa [Φ.dist' x hxM w hwM]
  let E : neighbourhood (ball y P.k) P.r ≃ neighbourhood (ball (Φ.f y) P.k) P.r :=
    { toFun := fun x => ⟨Φ.f x.val, hmap _ x.2⟩
      invFun := fun x => ⟨Φ.g x.val, hinv _ x.2⟩
      left_inv := fun x => Subtype.ext (Φ.gf _ (hsub (hcore x.2)))
      right_inv := fun x => Subtype.ext (Φ.fg _ (hsub' (hcore' x.2))) }
  have hins : ∀ x ∈ neighbourhood (ball y P.k) P.r, x ∈ neighbourhood (bondEnds e) s :=
    fun x hx => nbhd_mono (by omega) (hsub (hcore hx))
  let m' : Match (ball y P.k) (ball (Φ.f y) P.k) P.r :=
    { equiv := E
      changed := fun x => (Φ.mem_ball (hsub (hcore x.2)) hyM _).symm
      adjacency := fun x x' => by
        change siteDist (Φ.f x.val) (Φ.f x'.val) = 1 ↔ _
        rw [Φ.dist _ (hsub (hcore x.2)) _ (hsub (hcore x'.2))]
      sign := m.sign
      shift := m.shift
      sign_ok := m.sign_ok
      sameGrid := m.sameGrid
      same_side := m.same_side
      cross := m.cross
      coordinate := fun x j => by
        have h := m.coordinate ⟨x.val, hins _ x.2⟩ j
        rw [← hf ⟨x.val, hins _ x.2⟩] at h
        exact h
      margin := fun x hx j hj => by
        obtain ⟨a, ha, h1⟩ := hball x hx
        obtain ⟨k1, k2⟩ := m.margin a ha j hj
        exact val_near_site h1 hT j k1 k2
      target_margin := fun w hw j hsame hj => by
        have hwM : w ∈ neighbourhood (bondEnds e') (P.patchRad d Dsw) :=
          hsub' (P.ball_subset_readSet _ (by omega) hw)
        have h2 := (Φ.symm.mem_ball hwM (near_mem (near_image Φ hy)) P.k).mpr hw
        change Φ.g w ∈ ball (Φ.g (Φ.f y)) P.k at h2
        rw [Φ.gf y hyM] at h2
        obtain ⟨a, ha, h1⟩ := hball _ h2
        have haM : a ∈ neighbourhood (bondEnds e) (P.patchRad d Dsw) := subset_nbhd _ _ ha
        have h3 := Φ.dist _ (hbM h2) a haM
        rw [Φ.fg w hwM] at h3
        obtain ⟨k1, k2⟩ := m.target_margin _ (Φ.mapsA a ha) j hsame hj
        exact val_near_site (h3.le.trans h1) hT j k1 k2 }
  have hτ := abs_step S ht
  refine (hagree (ball y P.k) (ball (Φ.f y) P.k) y P.r Finset.Subset.rfl le_rfl m' hm
    (q, P.phi S.dim high y z t q) ?_ (q', P.phi S.dim high (Φ.f y) z t q') ?_
    (fun x => (hq _ (hcore x.2)).symm) fun x => ?_).symm
  · exact incrementPairs_phi P S.radii S.side S.dim S.tau_pos high y z hτ hch
  · exact incrementPairs_phi P S.radii (S.side.trans (MovesMixture.match_sides m)) S.dim
      S.tau_pos high (Φ.f y) z hτ (image_chords Φ hy hq hch)
  · change P.phi S.dim high y z t q x.val = P.phi S.dim high (Φ.f y) z t q' (Φ.f x.val)
    unfold Par.phi
    rw [eta_iso Φ P high hyM (hsub (hcore x.2)), hq _ (hcore x.2)]

end

end SigmaModel.CompactTerminalSelectors
