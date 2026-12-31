module

public import SigmaModel.Proofs.Moves.InitialSelectors.Candidate
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureMatch

/-!
# The initial rules, their matches and symmetries (P2:L1583–1588, L1726–1769)

The core of a bond label is its two ends and the core of a site label is the site. The rule of a
label chooses uniformly an ordered pair of adjacent sites near the core and applies the flow of
this pair. It depends on the label only through the core, so a match or a symmetry of the patches
which carries core to core carries rule to rule.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.MovesInitialSelectors

open SigmaModel.MovesMixture

variable {n R R' : ℕ} [NeZero R] [NeZero R']

/-! ### Cores and candidates -/

/-- The sites on which the rule of a label is built. -/
@[expose] def core : InitialLabel R → Finset (Site R R)
  | .inl e => {e.1, e.tip}
  | .inr x => {x}

/-- The centre of a label. -/
@[expose] def labelCentre : InitialLabel R → Site R R
  | .inl e => e.1
  | .inr x => x

/-- The ordered adjacent pairs in the square of radius `K` about a core. -/
@[expose] def cands (A : Finset (Site R R)) (K : ℕ) : Finset (Site R R × Site R R) :=
  (thick A K ×ˢ thick A K).filter fun p => siteDist p.1 p.2 = 1

theorem mem_cands {A : Finset (Site R R)} {K : ℕ} {p : Site R R × Site R R} :
    p ∈ cands A K ↔ p.1 ∈ thick A K ∧ p.2 ∈ thick A K ∧ siteDist p.1 p.2 = 1 := by
  simp [cands, and_assoc]

omit [NeZero R] in
theorem siteDist_step (hR : 3 ≤ R) (x : Site R R) (i : Fin 2) :
    siteDist x (x + step R R i) = 1 := by
  have : NeZero R := ⟨by omega⟩
  have h : x + step R R i ∈ Finset.univ.filter fun x' => siteDist x x' = 1 := by
    rw [adjacent_eq hR]
    fin_cases i <;> simp
  exact (Finset.mem_filter.mp h).2

omit [NeZero R] in
theorem labelCentre_mem (j : InitialLabel R) : labelCentre j ∈ core j := by
  cases j <;> simp [core, labelCentre]

omit [NeZero R] in
theorem card_core (j : InitialLabel R) : (core j).card ≤ 2 := by
  cases j with
  | inl e => exact Finset.card_le_two
  | inr x => exact (Finset.card_singleton x).le.trans one_le_two

omit [NeZero R] in
theorem core_near (hR : 3 ≤ R) (j : InitialLabel R) {a : Site R R} (ha : a ∈ core j) :
    siteMaxDist a (labelCentre j) ≤ 1 := by
  cases j with
  | inl e =>
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact (siteMaxDist_self _).le.trans zero_le_one
    · rw [Finset.mem_singleton.mp h, siteMaxDist_comm']
      exact (siteMaxDist_le_siteDist _ _).trans (siteDist_step hR e.1 e.2).le
  | inr x =>
    rw [Finset.mem_singleton.mp ha]
    exact (siteMaxDist_self _).le.trans zero_le_one

theorem cands_nonempty (hR : 3 ≤ R) (j : InitialLabel R) {K : ℕ} (hK : 1 ≤ K) :
    (cands (core j) K).Nonempty := by
  let a := labelCentre j
  refine ⟨(a, a + step R R 0), mem_cands.mpr ⟨?_, ?_, siteDist_step hR a 0⟩⟩
  · exact subset_thick _ _ (labelCentre_mem j)
  · refine mem_thick.mpr ⟨a, labelCentre_mem j, ?_⟩
    rw [siteMaxDist_comm']
    exact ((siteMaxDist_le_siteDist _ _).trans (siteDist_step hR a 0).le).trans hK

theorem card_cands (j : InitialLabel R) (K : ℕ) :
    (cands (core j) K).card ≤ (2 * (2 * K + 1) ^ 2) ^ 2 := by
  have h : (thick (core j) K).card ≤ 2 * (2 * K + 1) ^ 2 :=
    (card_thick_le _ _).trans (Nat.mul_le_mul_right _ (card_core j))
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul h h

/-- The geometry of one candidate. -/
theorem cands_geometry {j : InitialLabel R} {K k : ℕ} {p : Site R R × Site R R}
    (hp : p ∈ cands (core j) K) :
    (∀ x, siteMaxDist x p.1 ≤ k → x ∈ thick (core j) (K + k)) ∧
      thick {p.1} (k + 1) ⊆ thick (core j) (K + k + 1) ∧ p.2 ∈ thick {p.1} (k + 1) := by
  obtain ⟨h1, -, h3⟩ := mem_cands.mp hp
  obtain ⟨a, ha, hpa⟩ := mem_thick.mp h1
  have key : ∀ (x : Site R R) (l : ℕ), siteMaxDist x p.1 ≤ l → x ∈ thick (core j) (K + l) := by
    intro x l hx
    have ht := siteMaxDist_triangle x p.1 a
    exact mem_thick.mpr ⟨a, ha, by omega⟩
  refine ⟨fun x hx => key x k hx, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_thick.mp hx
    rw [Finset.mem_singleton.mp hy] at hxy
    rw [Nat.add_assoc]
    exact key x (k + 1) hxy
  · refine mem_thick.mpr ⟨p.1, Finset.mem_singleton_self _, ?_⟩
    rw [siteMaxDist_comm']
    exact ((siteMaxDist_le_siteDist _ _).trans h3.le).trans (by omega)

/-! ### The rule -/

/-- One candidate of the rule of a label. -/
@[expose] noncomputable def initialCandidate (hn : 3 ≤ n) (δ h₀ t₀ b : ℝ) (k k₀ : ℕ)
    (j : InitialLabel R) (p : cands (core j) (k₀ + 1)) :
    MoveRule (Site R R) Empty (Site R R) id noObs n :=
  candidate hn δ h₀ t₀ b k p.1.1 p.1.2 (labelCentre j) (thick (core j) (k₀ + 1 + k))
    (thick (core j) (k₀ + 1 + k + 1))

/-- The rule of a label: a uniformly chosen candidate. -/
@[expose] noncomputable def initialRule (hn : 3 ≤ n) (δ h₀ t₀ b : ℝ) (k k₀ : ℕ)
    (j : InitialLabel R) : MoveRule (Site R R) Empty (Site R R) id noObs n :=
  mixture (initialCandidate hn δ h₀ t₀ b k k₀ j) (labelCentre j)
    (thick (core j) (k₀ + 1 + k)) (thick (core j) (k₀ + 1 + k + 1))

/-! ### Matches -/

section Match

variable {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ} {m : Match A A' s}
  (P : RulePatchMap (id : Site R R → Site R R) noObs (id : Site R' R' → Site R' R') noObs m)

/-- A match of neighbourhoods as a map of sites. -/
@[expose] def matchFun (m : Match A A' s) (x : Site R R) : Site R' R' :=
  if h : x ∈ neighbourhood A s then (m.equiv ⟨x, h⟩).val else 0

theorem matchFun_eq {x : Site R R} (h : x ∈ neighbourhood A s) :
    matchFun m x = (m.equiv ⟨x, h⟩).val :=
  dite_eq_left h

theorem cutoff_match {y : Site R R} {r k : ℕ} (hy : y ∈ neighbourhood A r)
    (hys : y ∈ neighbourhood A s) (hk : 2 ≤ k) (hrk : r + 2 * k ≤ s) (hkR : 2 * k < R)
    {x : Site R R} (hx : x ∈ neighbourhood A s) :
    logMoveCutoff (matchFun m y) k (matchFun m x) = logMoveCutoff y k x := by
  rw [matchFun_eq hys, matchFun_eq hx]
  have hle := match_siteMaxDist_le_iff m ⟨y, hys⟩ ⟨x, hx⟩ hy hrk hkR
  by_cases h : siteMaxDist x y ≤ k
  · exact cutoff_congr (match_siteMaxDist m ⟨y, hys⟩ ⟨x, hx⟩ hy h hrk hkR)
  · have h' := mt hle.mpr h
    rw [cutoff_eq_zero hk (y := y) (x := x) (by omega), cutoff_eq_zero hk]
    exact (Nat.lt_of_not_le h').le

theorem flow_agree (hn : 3 ≤ n) (t₀ t : ℝ) (z : Sph n) {y : Site R R} {r k : ℕ}
    (hy : y ∈ neighbourhood A r) (hys : y ∈ neighbourhood A s) (hk : 2 ≤ k)
    (hrk : r + 2 * k ≤ s) (hkR : 2 * k < R)
    {q : Config (Site R R) n × Config Empty n} {q' : Config (Site R' R') n × Config Empty n}
    (h : P.agree q q') :
    P.agree (flowTri hn k t₀ y t z q) (flowTri hn k t₀ (matchFun m y) t z q') := by
  refine ⟨fun x => ?_, fun e => e.val.elim⟩
  have hx : x.val ∈ neighbourhood A s := x.2
  have he : (P.fine x).val = matchFun m x.val := by
    rw [matchFun_eq hx]
    exact P.fine_block x
  change flowSphere hn (logMoveCutoff y k x.val * t₀ * t) z (q.1 x.val) =
    flowSphere hn (logMoveCutoff (matchFun m y) k (P.fine x).val * t₀ * t) z
      (q'.1 (P.fine x).val)
  rw [← h.1 x, he, cutoff_match hy hys hk hrk hkR hx]

theorem marksAgree_candidate (hn : 3 ≤ n) (δ h₀ t₀ b : ℝ) {k r : ℕ} (hk : 2 ≤ k)
    (hrk : r + 2 * (k + 1) ≤ s) (hkR : 2 * (k + 1) < R) {y y' c : Site R R}
    {M Pt : Finset (Site R R)} {c' : Site R' R'} {M' Pt' : Finset (Site R' R')}
    (hy : y ∈ neighbourhood A r) (hy' : y' ∈ thick {y} (k + 1)) :
    MarksAgree P (candidate hn δ h₀ t₀ b k y y' c M Pt)
      (candidate hn δ h₀ t₀ b k (matchFun m y) (matchFun m y') c' M' Pt') true := by
  have hys : y ∈ neighbourhood A s := by
    obtain ⟨a, ha, h⟩ := mem_nbhd.mp hy
    exact mem_nbhd.mpr ⟨a, ha, by omega⟩
  have hnear : ∀ x, siteMaxDist x y ≤ k + 1 → x ∈ neighbourhood A s := by
    intro x hx
    obtain ⟨a, ha, h⟩ := mem_nbhd.mp hy
    have h1 := Bg.PathGeometry.dist_triangle x y a
    have h2 := siteDist_le_two_mul x y
    exact mem_nbhd.mpr ⟨a, ha, by omega⟩
  have hball : ∀ x ∈ thick {y} (k + 1), siteMaxDist x y ≤ k + 1 := by
    intro x hx
    obtain ⟨a, ha, h⟩ := mem_thick.mp hx
    rwa [Finset.mem_singleton.mp ha] at h
  have hmem : ∀ x : Site R' R', ∀ w : Site R' R', siteMaxDist x w ≤ k + 1 →
      x ∈ thick {w} (k + 1) := fun x w h =>
    mem_thick.mpr ⟨w, Finset.mem_singleton_self _, h⟩
  have htr : Transport k y (matchFun m y) (matchFun m) := by
    refine ⟨fun x hx => hmem _ _ ?_, fun x hx x' hx' he => ?_, fun w hw => ?_,
      fun x hx x' hx' => ?_, fun x hx => ?_⟩
    · have h := hball x hx
      rw [matchFun_eq (hnear x h), matchFun_eq hys,
        match_siteMaxDist m ⟨y, hys⟩ ⟨x, hnear x h⟩ hy h hrk hkR]
      exact h
    · rw [matchFun_eq (hnear x (hball x hx)), matchFun_eq (hnear x' (hball x' hx'))] at he
      exact congrArg Subtype.val (m.equiv.injective (Subtype.ext he))
    · obtain ⟨a, ha, h⟩ := mem_thick.mp hw
      rw [Finset.mem_singleton.mp ha, matchFun_eq hys] at h
      obtain ⟨x, hx, he⟩ := match_exists m ⟨y, hys⟩ hy hrk hkR h
      refine ⟨x.val, mem_thick.mpr ⟨y, Finset.mem_singleton_self _, hx⟩, ?_⟩
      rw [matchFun_eq x.2]
      exact he
    · rw [matchFun_eq (hnear x (hball x hx)), matchFun_eq (hnear x' (hball x' hx'))]
      exact m.adjacency _ _
    · have h := hball x hx
      refine cutoff_congr ?_
      rw [matchFun_eq (hnear x h), matchFun_eq hys]
      exact match_siteMaxDist m ⟨y, hys⟩ ⟨x, hnear x h⟩ hy h hrk hkR
  refine ⟨Homeomorph.refl (Sph n), MeasurePreserving.id _, fun _ => rfl,
    fun q q' h (z : Sph n) => ?_⟩
  have hfl : ∀ t : ℝ, P.agree (flowTri hn k t₀ y t z q)
      (flowTri hn k t₀ (matchFun m y) t z q') := fun t =>
    flow_agree P hn t₀ t z hy hys hk (by omega) (by omega) h
  refine ⟨?_, hfl 1, ?_, fun _ t _ _ => hfl t⟩
  · refine weight_transport htr rfl rfl hy' (fun x hx => ?_) δ h₀ b z
    have hxs := hnear x (hball x hx)
    have h1 := h.1 ⟨x, hxs⟩
    have h2 : (P.fine ⟨x, hxs⟩).val = matchFun m x := by
      rw [matchFun_eq hxs]
      exact P.fine_block ⟨x, hxs⟩
    rwa [h2] at h1
  · change P.agree ((flowTri hn k t₀ y 1 z).symm q)
      ((flowTri hn k t₀ (matchFun m y) 1 z).symm q')
    rw [flowTri_symm, flowTri_symm]
    exact hfl (-1)

/-- The rules of two labels agree on a match which carries core to core. -/
theorem rulesAgree_initial (hn : 3 ≤ n) (δ h₀ t₀ b : ℝ) {k k₀ : ℕ} (hk : 2 ≤ k)
    (j : InitialLabel R) (j' : InitialLabel R') (hA : core j ⊆ A) (hA' : core j' ⊆ A')
    (hcore : ∀ x : neighbourhood A s, x.val ∈ core j ↔ (m.equiv x).val ∈ core j')
    (hs : 10 * (k₀ + k + 4) ≤ s) (hR : 100 * (k₀ + k + 4) ≤ R) :
    P.rulesAgree (initialRule hn δ h₀ t₀ b k k₀ j) (initialRule hn δ h₀ t₀ b k k₀ j') true := by
  have hRR : R ≤ R' := match_sides m
  have hth : ∀ (K : ℕ), K ≤ k₀ + k + 2 → ∀ x : neighbourhood A s,
      x.val ∈ thick (core j) K ↔ (m.equiv x).val ∈ thick (core j') K := fun K hK =>
    match_mem_thick m hA hA' hcore (by omega) (by omega)
  have hsub : thick (core j) (k₀ + 1) ⊆ neighbourhood A s :=
    thick_subset_neighbourhood hA (by omega)
  have hsub' : thick (core j') (k₀ + 1) ⊆ neighbourhood A' s :=
    thick_subset_neighbourhood hA' (by omega)
  have hmap : ∀ p : cands (core j) (k₀ + 1),
      (matchFun m p.1.1, matchFun m p.1.2) ∈ cands (core j') (k₀ + 1) := by
    intro p
    obtain ⟨h1, h2, h3⟩ := mem_cands.mp p.2
    refine mem_cands.mpr ⟨?_, ?_, ?_⟩
    · rw [matchFun_eq (hsub h1)]
      exact (hth _ (by omega) ⟨_, hsub h1⟩).mp h1
    · rw [matchFun_eq (hsub h2)]
      exact (hth _ (by omega) ⟨_, hsub h2⟩).mp h2
    · rw [matchFun_eq (hsub h1), matchFun_eq (hsub h2)]
      exact (m.adjacency _ _).mpr h3
  let f : cands (core j) (k₀ + 1) → cands (core j') (k₀ + 1) := fun p => ⟨_, hmap p⟩
  have hinj : ∀ x ∈ neighbourhood A s, ∀ x' ∈ neighbourhood A s,
      matchFun m x = matchFun m x' → x = x' := by
    intro x hx x' hx' h
    rw [matchFun_eq hx, matchFun_eq hx'] at h
    exact congrArg Subtype.val (m.equiv.injective (Subtype.ext h))
  have hf : Function.Bijective f := by
    constructor
    · intro p p' h
      have h' := Subtype.mk.inj h
      obtain ⟨h1, h2, -⟩ := mem_cands.mp p.2
      obtain ⟨h1', h2', -⟩ := mem_cands.mp p'.2
      exact Subtype.ext (Prod.ext
        (hinj _ (hsub h1) _ (hsub h1') (congrArg Prod.fst h'))
        (hinj _ (hsub h2) _ (hsub h2') (congrArg Prod.snd h')))
    · rintro ⟨⟨w, w'⟩, hw⟩
      obtain ⟨h1, h2, h3⟩ := mem_cands.mp hw
      have key : ∀ v ∈ thick (core j') (k₀ + 1),
          ∃ x ∈ thick (core j) (k₀ + 1), ∃ h : x ∈ neighbourhood A s,
            (m.equiv ⟨x, h⟩).val = v := by
        intro v hv
        let x := m.equiv.symm ⟨v, hsub' hv⟩
        have he : (m.equiv x).val = v := by simp [x]
        exact ⟨x.val, (hth _ (by omega) x).mpr (by rw [he]; exact hv), x.2, he⟩
      obtain ⟨x, hx, hxs, he⟩ := key w h1
      obtain ⟨x', hx', hxs', he'⟩ := key w' h2
      have hadj : siteDist x x' = 1 := by
        refine (m.adjacency ⟨x, hxs⟩ ⟨x', hxs'⟩).mp ?_
        rw [he, he']
        exact h3
      refine ⟨⟨(x, x'), mem_cands.mpr ⟨hx, hx', hadj⟩⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change matchFun m x = w
        rw [matchFun_eq hxs, he]
      · change matchFun m x' = w'
        rw [matchFun_eq hxs', he']
  refine rulesAgree_mixture (thick_subset_neighbourhood hA (by omega))
    (thick_subset_neighbourhood hA' (by omega)) (hth _ (by omega)) (hth _ (by omega))
    (fun _ => inferInstanceAs (BorelSpace (Sph n)))
    (fun _ => inferInstanceAs (BorelSpace (Sph n))) (Equiv.ofBijective f hf) fun p => ?_
  obtain ⟨h1, -, -⟩ := mem_cands.mp p.2
  obtain ⟨-, -, hy'⟩ := cands_geometry (k := k) p.2
  have hy : p.1.1 ∈ neighbourhood A (2 * (k₀ + 1)) := by
    obtain ⟨a, ha, h⟩ := mem_thick.mp h1
    have h2 := siteDist_le_two_mul p.1.1 a
    exact mem_nbhd.mpr ⟨a, hA ha, by omega⟩
  exact marksAgree_candidate P hn δ h₀ t₀ b hk (by omega) (by omega) hy hy'

end Match

/-! ### Cores and patches -/

omit [NeZero R] in
/-- Two squares of one small radius, one in the other, have one centre. -/
theorem ball_center_unique {a b : Site R R} {r : ℕ} (hr : 4 * r < R) (h : ball a r ⊆ ball b r) :
    a = b := by
  have : NeZero R := ⟨by omega⟩
  have hmem : ∀ u v : ℤ, u.natAbs ≤ r → v.natAbs ≤ r →
      (a.1 + (u : ZMod R) - b.1).valMinAbs.natAbs ≤ r ∧
      (a.2 + (v : ZMod R) - b.2).valMinAbs.natAbs ≤ r := by
    intro u v hu hv
    let x : Site R R := (a.1 + (u : ZMod R), a.2 + (v : ZMod R))
    have hx : x ∈ ball a r := by
      rw [CompactPass.mem_ball_iff, siteMaxDist_comm']
      unfold siteMaxDist
      change max (a.1 + (u : ZMod R) - a.1).valMinAbs.natAbs
        (a.2 + (v : ZMod R) - a.2).valMinAbs.natAbs ≤ r
      rw [add_sub_cancel_left, add_sub_cancel_left, valMinAbs_cast_of_small (by omega),
        valMinAbs_cast_of_small (by omega)]
      omega
    have h1 := (CompactPass.mem_ball_iff b x r).mp (h hx)
    rw [siteMaxDist_comm'] at h1
    unfold siteMaxDist at h1
    change max (a.1 + (u : ZMod R) - b.1).valMinAbs.natAbs
      (a.2 + (v : ZMod R) - b.2).valMinAbs.natAbs ≤ r at h1
    omega
  have key : ∀ p q : ZMod R, (∀ u : ℤ, u.natAbs ≤ r → (p + u - q).valMinAbs.natAbs ≤ r) →
      p = q := by
    intro p q hpq
    set d : ℤ := (p - q).valMinAbs with hd
    have hdc : (d : ZMod R) = p - q := ZMod.coe_valMinAbs _
    have hd0 : d.natAbs ≤ r := by
      have := hpq 0 (by simp)
      rwa [Int.cast_zero, add_zero] at this
    have e : ∀ u : ℤ, u.natAbs ≤ r → (p + u - q).valMinAbs = d + u := by
      intro u hu
      have : p + (u : ZMod R) - q = ((d + u : ℤ) : ZMod R) := by
        rw [Int.cast_add, hdc]
        ring
      rw [this, valMinAbs_cast_of_small (by omega)]
    have h1 := hpq r (by simp)
    have h2 := hpq (-r) (by simp)
    rw [e r (by simp)] at h1
    rw [e (-r) (by simp)] at h2
    have h0 : d = 0 := by omega
    rw [h0, Int.cast_zero] at hdc
    exact sub_eq_zero.mp hdc.symm
  refine Prod.ext (key _ _ fun u hu => ?_) (key _ _ fun v hv => ?_)
  · exact (hmem u 0 hu (by simp)).1
  · exact (hmem 0 v (by simp) hv).2

theorem three_le_card_ball (hR : 3 ≤ R) (x : Site R R) {r : ℕ} (hr : 1 ≤ r) :
    3 ≤ (ball x r).card := by
  have h1 : (1 : ZMod R) ≠ 0 := by
    have : Fact (1 < R) := ⟨by omega⟩
    exact one_ne_zero
  have hm : ∀ i : Fin 2, x + step R R i ∈ ball x r := fun i => by
    rw [CompactPass.mem_ball_iff]
    exact ((siteMaxDist_le_siteDist _ _).trans (siteDist_step hR x i).le).trans hr
  have h : ({x, x + step R R 0, x + step R R 1} : Finset (Site R R)) ⊆ ball x r := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [CompactPass.mem_ball_iff, siteMaxDist_self]
      exact Nat.zero_le _
    · exact hm 0
    · exact hm 1
  refine le_of_eq_of_le ?_ (Finset.card_le_card h)
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · intro he
    have := congrArg Prod.fst (add_left_cancel he)
    simp [step] at this
    exact h1 this
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro he
      have := congrArg Prod.fst (left_eq_add.mp he)
      simp [step] at this
      exact h1 this
    · intro he
      have := congrArg Prod.snd (left_eq_add.mp he)
      simp [step] at this
      exact h1 this

theorem core_subset_patch (d : Tests) (j : InitialLabel R) : core j ⊆ initialPatch d j := by
  cases j with
  | inl e => exact Finset.Subset.refl _
  | inr x =>
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    change x ∈ ball x (d.rcut + 1)
    rw [CompactPass.mem_ball_iff, siteMaxDist_self]
    exact Nat.zero_le _

/-- A match of the initial patches carries core to core. -/
theorem core_match (d : Tests) {j : InitialLabel R} {j' : InitialLabel R'} {s : ℕ}
    (m : Match (initialPatch d j) (initialPatch d j') s) (hR : 4 * (d.rcut + 1) < R)
    (hR3 : 3 ≤ R) (hs : 2 * (d.rcut + 1) ≤ s)
    (x : neighbourhood (initialPatch d j) s) :
    x.val ∈ core j ↔ (m.equiv x).val ∈ core j' := by
  have hRR : R ≤ R' := match_sides m
  have hmem : ∀ a ∈ initialPatch d j, a ∈ neighbourhood (initialPatch d j) s := fun a ha =>
    mem_nbhd.mpr ⟨a, ha, by simp [siteDist]⟩
  have hmem' : ∀ a ∈ initialPatch d j', a ∈ neighbourhood (initialPatch d j') s := fun a ha =>
    mem_nbhd.mpr ⟨a, ha, by simp [siteDist]⟩
  have hfw : (initialPatch d j).card ≤ (initialPatch d j').card := by
    refine Finset.card_le_card_of_injOn (matchFun m) (fun a ha => ?_) fun a ha a' ha' he => ?_
    · rw [matchFun_eq (hmem a ha)]
      exact (m.changed ⟨a, hmem a ha⟩).mp ha
    · rw [matchFun_eq (hmem a ha), matchFun_eq (hmem a' ha')] at he
      exact congrArg Subtype.val (m.equiv.injective (Subtype.ext he))
  have hpre : ∀ z, ∀ hz : z ∈ initialPatch d j',
      (m.equiv.symm ⟨z, hmem' z hz⟩).val ∈ initialPatch d j := by
    intro z hz
    refine (m.changed _).mpr ?_
    rwa [Equiv.apply_symm_apply]
  have hbw : (initialPatch d j').card ≤ (initialPatch d j).card := by
    refine Finset.card_le_card_of_injOn
      (fun z => if h : z ∈ initialPatch d j' then (m.equiv.symm ⟨z, hmem' z h⟩).val else 0)
      (fun z hz => ?_) fun z hz z' hz' he => ?_
    · have hz' : z ∈ initialPatch d j' := hz
      dsimp only
      rw [dite_eq_left hz']
      exact hpre z hz'
    · have h1 : z ∈ initialPatch d j' := hz
      have h2 : z' ∈ initialPatch d j' := hz'
      simp only [dite_eq_left h1, dite_eq_left h2] at he
      exact congrArg Subtype.val (m.equiv.symm.injective (Subtype.ext he))
  have hcard := le_antisymm hfw hbw
  cases j with
  | inl e =>
    cases j' with
    | inl e' => exact m.changed x
    | inr x' =>
      have h1 := three_le_card_ball (le_trans hR3 hRR) x' (r := d.rcut + 1) (by omega)
      have h2 : (initialPatch d (.inl e : InitialLabel R)).card ≤ 2 := card_core (.inl e)
      change _ = (ball x' (d.rcut + 1)).card at hcard
      omega
  | inr a =>
    cases j' with
    | inl e' =>
      have h1 := three_le_card_ball hR3 a (r := d.rcut + 1) (by omega)
      have h2 : (initialPatch d (.inl e' : InitialLabel R')).card ≤ 2 := card_core (.inl e')
      change (ball a (d.rcut + 1)).card = _ at hcard
      omega
    | inr a' =>
      have ha : a ∈ initialPatch d (.inr a : InitialLabel R) :=
        core_subset_patch d _ (Finset.mem_singleton_self a)
      have h0 : a ∈ neighbourhood (initialPatch d (.inr a : InitialLabel R)) 0 :=
        mem_nbhd.mpr ⟨a, ha, by simp [siteDist]⟩
      have he : a' = (m.equiv ⟨a, hmem a ha⟩).val := by
        refine ball_center_unique (r := d.rcut + 1) (by omega) fun z hz => ?_
        have hz' : z ∈ initialPatch d (.inr a' : InitialLabel R') := hz
        have hy := hpre z hz'
        set y := m.equiv.symm ⟨z, hmem' z hz'⟩ with hydef
        have hye : (m.equiv y).val = z := by rw [hydef, Equiv.apply_symm_apply]
        have hyd : siteMaxDist y.val a ≤ d.rcut + 1 := by
          rw [siteMaxDist_comm']
          exact (CompactPass.mem_ball_iff a y.val _).mp hy
        have h := match_siteMaxDist m ⟨a, hmem a ha⟩ y h0 hyd (by omega) (by omega)
        rw [hye] at h
        rw [CompactPass.mem_ball_iff, siteMaxDist_comm', h]
        exact hyd
      change x.val ∈ ({a} : Finset _) ↔ (m.equiv x).val ∈ ({a'} : Finset _)
      rw [Finset.mem_singleton, Finset.mem_singleton]
      constructor
      · intro h
        exact (congrArg (fun w => (m.equiv w).val) (Subtype.ext h)).trans he.symm
      · intro h
        exact congrArg Subtype.val (m.equiv.injective (Subtype.ext (h.trans he)))

/-! ### Symmetries -/

theorem core_symmetry (d : Tests) {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ)
    (hR : 4 * (d.rcut + 1) < R) (hR3 : 3 ≤ R) {j j' : InitialLabel R}
    (h : initialPatch d j' = (initialPatch d j).map σ.toEmbedding) :
    core j' = (core j).map σ.toEmbedding := by
  have hcard : (initialPatch d j').card = (initialPatch d j).card := by
    rw [h, Finset.card_map]
  cases j with
  | inl e =>
    cases j' with
    | inl e' => exact h
    | inr x' =>
      have h1 := three_le_card_ball hR3 x' (r := d.rcut + 1) (by omega)
      have h2 : (initialPatch d (.inl e : InitialLabel R)).card ≤ 2 := card_core (.inl e)
      change (ball x' (d.rcut + 1)).card = _ at hcard
      omega
  | inr a =>
    cases j' with
    | inl e' =>
      have h1 := three_le_card_ball hR3 a (r := d.rcut + 1) (by omega)
      have h2 : (initialPatch d (.inl e' : InitialLabel R)).card ≤ 2 := card_core (.inl e')
      change _ = (ball a (d.rcut + 1)).card at hcard
      omega
    | inr a' =>
      have he : a' = σ a := by
        refine ball_center_unique (r := d.rcut + 1) hR fun z hz => ?_
        have hz' : z ∈ (ball a (d.rcut + 1)).map σ.toEmbedding := by
          change z ∈ (initialPatch d (.inr a : InitialLabel R)).map σ.toEmbedding
          rw [← h]
          exact hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz'
        rw [CompactPass.mem_ball_iff] at hw ⊢
        change siteMaxDist (σ a) (σ w) ≤ _
        rwa [torusSymmetry_siteMaxDist hσ]
      change ({a'} : Finset _) = ({a} : Finset _).map σ.toEmbedding
      rw [Finset.map_singleton, he]
      rfl

theorem cutoff_symmetry {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ) (y x : Site R R)
    (k : ℕ) : logMoveCutoff (σ y) k (σ x) = logMoveCutoff y k x :=
  cutoff_congr (torusSymmetry_siteMaxDist hσ x y)

theorem marksConj_candidate (hn : 3 ≤ n) (δ h₀ t₀ b : ℝ) (k : ℕ) {σ : Site R R ≃ Site R R}
    (hσ : TorusSymmetry σ) {y y' c c' : Site R R} {M Pt M' Pt' : Finset (Site R R)}
    (hy' : y' ∈ thick {y} (k + 1)) :
    MarksConj (fun r : Config (Site R R) n × Config Empty n =>
        (r.1 ∘ σ.symm, r.2 ∘ (Equiv.refl Empty).symm)) true
      (candidate hn δ h₀ t₀ b k y y' c M Pt)
      (candidate hn δ h₀ t₀ b k (σ y) (σ y') c' M' Pt') := by
  have hth : thick {σ y} (k + 1) = (thick {y} (k + 1)).map σ.toEmbedding := by
    rw [← torusSymmetry_thick hσ, Finset.map_singleton]
    rfl
  have htr : Transport k y (σ y) σ := by
    refine ⟨fun x hx => ?_, fun _ _ _ _ he => σ.injective he, fun w hw => ?_,
      fun x _ x' _ => ?_, fun x _ => cutoff_symmetry hσ y x k⟩
    · rw [hth]
      exact Finset.mem_map_of_mem _ hx
    · rw [hth] at hw
      exact Finset.mem_map.mp hw
    · rw [torusSymmetry_siteDist hσ]
  have hfl : ∀ (t : ℝ) (z : Sph n) (r : Config (Site R R) n × Config Empty n),
      flowTri hn k t₀ (σ y) t z (r.1 ∘ σ.symm, r.2 ∘ (Equiv.refl Empty).symm) =
        ((flowTri hn k t₀ y t z r).1 ∘ σ.symm,
          (flowTri hn k t₀ y t z r).2 ∘ (Equiv.refl Empty).symm) := by
    intro t z r
    refine Prod.ext (funext fun x => ?_) (funext fun e => e.elim)
    change flowSphere hn (logMoveCutoff (σ y) k x * t₀ * t) z (r.1 (σ.symm x)) =
      flowSphere hn (logMoveCutoff y k (σ.symm x) * t₀ * t) z (r.1 (σ.symm x))
    rw [← cutoff_symmetry hσ y (σ.symm x), Equiv.apply_symm_apply]
  refine ⟨Homeomorph.refl (Sph n), MeasurePreserving.id _, fun _ => rfl,
    fun r (z : Sph n) => ⟨?_, hfl 1 z r, fun _ t _ _ => hfl t z r⟩⟩
  exact (weight_transport htr rfl rfl hy' (q' := r.1 ∘ σ.symm)
    (fun x _ => by rw [Function.comp_apply, Equiv.symm_apply_apply]) δ h₀ b z).symm

/-- The rules commute with a symmetry of the torus which carries core to core. -/
theorem symmetric_initial (hn : 3 ≤ n) (δ h₀ t₀ b : ℝ) (k k₀ : ℕ) {σ : Site R R ≃ Site R R}
    (hσ : TorusSymmetry σ) {j j' : InitialLabel R} (h : core j' = (core j).map σ.toEmbedding) :
    (initialRule hn δ h₀ t₀ b k k₀ j' :
        MoveRule (Site R R) Empty (Site R R) id noObs n).patch =
      (initialRule hn δ h₀ t₀ b k k₀ j).patch.map σ.toEmbedding ∧
    (initialRule hn δ h₀ t₀ b k k₀ j' :
        MoveRule (Site R R) Empty (Site R R) id noObs n).moving =
      (initialRule hn δ h₀ t₀ b k k₀ j).moving.map σ.toEmbedding ∧
    MarksConj (fun r : Config (Site R R) n × Config Empty n =>
        (r.1 ∘ σ.symm, r.2 ∘ (Equiv.refl Empty).symm)) true
      (initialRule hn δ h₀ t₀ b k k₀ j) (initialRule hn δ h₀ t₀ b k k₀ j') := by
  have hth : ∀ K, thick (core j') K = (thick (core j) K).map σ.toEmbedding := fun K => by
    rw [h, torusSymmetry_thick hσ]
  have hmem : ∀ (K : ℕ) (x : Site R R), σ x ∈ thick (core j') K ↔ x ∈ thick (core j) K :=
    fun K x => by
      rw [hth]
      exact Finset.mem_map' σ.toEmbedding
  refine ⟨hth _, hth _, ?_⟩
  have hmap : ∀ p : cands (core j) (k₀ + 1),
      (σ p.1.1, σ p.1.2) ∈ cands (core j') (k₀ + 1) := by
    intro p
    obtain ⟨h1, h2, h3⟩ := mem_cands.mp p.2
    exact mem_cands.mpr ⟨(hmem _ _).mpr h1, (hmem _ _).mpr h2,
      (torusSymmetry_siteDist hσ _ _).trans h3⟩
  let f : cands (core j) (k₀ + 1) → cands (core j') (k₀ + 1) := fun p => ⟨_, hmap p⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p p' he
      have h' := Subtype.mk.inj he
      exact Subtype.ext (Prod.ext (σ.injective (congrArg Prod.fst h'))
        (σ.injective (congrArg Prod.snd h')))
    · rintro ⟨⟨w, w'⟩, hw⟩
      obtain ⟨h1, h2, h3⟩ := mem_cands.mp hw
      obtain ⟨x, rfl⟩ := σ.surjective w
      obtain ⟨x', rfl⟩ := σ.surjective w'
      refine ⟨⟨(x, x'), mem_cands.mpr ⟨(hmem _ _).mp h1, (hmem _ _).mp h2, ?_⟩⟩, rfl⟩
      rwa [torusSymmetry_siteDist hσ] at h3
  refine marksConj_mixture (fun _ => inferInstanceAs (BorelSpace (Sph n)))
    (fun _ => inferInstanceAs (BorelSpace (Sph n))) (Equiv.ofBijective f hf) fun p => ?_
  obtain ⟨-, -, hy'⟩ := cands_geometry (k := k) p.2
  exact marksConj_candidate hn δ h₀ t₀ b k hσ hy'

end SigmaModel.MovesInitialSelectors
