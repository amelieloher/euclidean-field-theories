module

public import SigmaModel.Proofs.Ends.Weights.Smooth
public import SigmaModel.Proofs.Ends.Weights.Test
public import SigmaModel.Proofs.Ends.Weights.Compare
public import SigmaModel.Proofs.Moves.PenaltyJets.Bonds

/-!
# `CompactReplacementWeights`: isometries of patches (P2:L1769)

An isometry of the square of radius `D` about `y` with that about `y'`, which respects the square of
radius `r` inside, carries the sharp test of one centre to that of the other. Locality, matches and
symmetries of the torus are instances.
-/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.CompactPenaltyRegularity Set

namespace SigmaModel.CompactReplacementWeights

variable {R R' : ℕ} [NeZero R] [NeZero R']

/-- A bijection of the squares of radius `D` about `y` and `y'` which keeps the distances, the
centre and the square of radius `r`. -/
structure PatchIso (y : Site R R) (y' : Site R' R') (D r : ℕ) where
  e : {x // x ∈ ball y D} ≃ {x // x ∈ ball y' D}
  dist : ∀ a b, siteDist (e a).val (e b).val = siteDist a.val b.val
  centre : ∀ h : y ∈ ball y D, (e ⟨y, h⟩).val = y'
  mem : ∀ a, (e a).val ∈ ball y' r ↔ a.val ∈ ball y r

namespace PatchIso

variable {y : Site R R} {y' : Site R' R'} {D r : ℕ}

/-- The inverse isometry. -/
@[expose] def symm (Φ : PatchIso y y' D r) : PatchIso y' y D r where
  e := Φ.e.symm
  dist a b := by
    have := Φ.dist (Φ.e.symm a) (Φ.e.symm b)
    simpa using this.symm
  centre h := by
    have hy : y ∈ ball y D := mem_ball_of_dist (by simp [siteDist])
    have : Φ.e ⟨y, hy⟩ = ⟨y', h⟩ := Subtype.ext (Φ.centre hy)
    rw [← this, Φ.e.symm_apply_apply]
  mem a := by
    have := Φ.mem (Φ.e.symm a)
    simpa using this.symm

omit [NeZero R'] in
theorem symm_e_e (Φ : PatchIso y y' D r) (a) : Φ.symm.e (Φ.e a) = a := Φ.e.symm_apply_apply a

/-- The bond `b'` is the image of the bond `b`. -/
def Corr (Φ : PatchIso y y' D r) (b : Bond R) (b' : Bond R') : Prop :=
  ∃ (h1 : b.1 ∈ ball y D) (h2 : b.tip ∈ ball y D),
    Joins b' (Φ.e ⟨b.1, h1⟩).val (Φ.e ⟨b.tip, h2⟩).val

theorem exists_corr (Φ : PatchIso y y' D r) (hR : 3 ≤ R) {b : Bond R} (h1 : b.1 ∈ ball y D)
    (h2 : b.tip ∈ ball y D) : ∃ b', Φ.Corr b b' := by
  obtain ⟨b', hb'⟩ := exists_joins (x := (Φ.e ⟨b.1, h1⟩).val) (y := (Φ.e ⟨b.tip, h2⟩).val)
    (by rw [Φ.dist]; exact CompactPenaltyRegularity.siteDist_tip hR b)
  exact ⟨b', h1, h2, hb'⟩

omit [NeZero R'] in
theorem corr_symm (Φ : PatchIso y y' D r) {b : Bond R} {b' : Bond R'}
    (h : Φ.Corr b b') : Φ.symm.Corr b' b := by
  obtain ⟨h1, h2, hj⟩ := h
  have k : ∀ a a' : {x // x ∈ ball y D}, a.val = b.1 → a'.val = b.tip →
      (b'.1 = (Φ.e a).val ∧ b'.tip = (Φ.e a').val) ∨
        (b'.1 = (Φ.e a').val ∧ b'.tip = (Φ.e a).val) := by
    intro a a' ha ha'
    have e1 : a = ⟨b.1, h1⟩ := Subtype.ext ha
    have e2 : a' = ⟨b.tip, h2⟩ := Subtype.ext ha'
    rw [e1, e2]
    exact hj
  have inv : ∀ (w : Site R' R') (a : {x // x ∈ ball y D}) (hw : w ∈ ball y' D),
      w = (Φ.e a).val → (Φ.symm.e ⟨w, hw⟩).val = a.val := by
    intro w a hw h
    have : (⟨w, hw⟩ : {x // x ∈ ball y' D}) = Φ.e a := Subtype.ext h
    rw [this, Φ.symm_e_e]
  rcases hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have m1 : b'.1 ∈ ball y' D := e1 ▸ (Φ.e _).2
    have m2 : b'.tip ∈ ball y' D := e2 ▸ (Φ.e _).2
    refine ⟨m1, m2, Or.inl ⟨?_, ?_⟩⟩
    · rw [inv _ _ m1 e1]
    · rw [inv _ _ m2 e2]
  · have m1 : b'.1 ∈ ball y' D := e1 ▸ (Φ.e _).2
    have m2 : b'.tip ∈ ball y' D := e2 ▸ (Φ.e _).2
    refine ⟨m1, m2, Or.inr ⟨?_, ?_⟩⟩
    · rw [inv _ _ m2 e2]
    · rw [inv _ _ m1 e1]

omit [NeZero R] [NeZero R'] in
/-- A function of the two ends goes over to the image if its image does not see their order. -/
theorem corr_value {Φ : PatchIso y y' D r} {b : Bond R} {b' : Bond R'}
    (h : Φ.Corr b b') {α : Type*} (F : Site R R → Site R R → α) (F' : Site R' R' → Site R' R' → α)
    (hF' : ∀ a c, F' a c = F' c a)
    (hFF : ∀ a c : {x // x ∈ ball y D}, F' (Φ.e a).val (Φ.e c).val = F a.val c.val) :
    F' b'.1 b'.tip = F b.1 b.tip := by
  obtain ⟨h1, h2, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h
  · rw [e1, e2, hFF]
  · rw [e1, e2, hF', hFF]

omit [NeZero R] [NeZero R'] in
theorem corr_chord {Φ : PatchIso y y' D r} {b : Bond R} {b' : Bond R'}
    (h : Φ.Corr b b') {n : ℕ} {q : Config (Site R R) n} {p : Config (Site R' R') n}
    (hq : ∀ a, p (Φ.e a).val = q a.val) : chord p b' = chord q b :=
  corr_value h (fun a c => ‖(q a : Amb n) - q c‖) (fun a c => ‖(p a : Amb n) - p c‖)
    (fun _ _ => norm_sub_rev _ _) fun a c => by simp only [hq]

/-- Sums over corresponding sets of bonds agree. -/
theorem sum_corr (Φ : PatchIso y y' D r) (hR : 3 ≤ R) (hR' : 3 ≤ R') {T : Finset (Bond R)}
    {T' : Finset (Bond R')} (hT : ∀ b ∈ T, b.1 ∈ ball y D ∧ b.tip ∈ ball y D)
    (hT' : ∀ b ∈ T', b.1 ∈ ball y' D ∧ b.tip ∈ ball y' D)
    (hTT : ∀ b b', Φ.Corr b b' → (b ∈ T ↔ b' ∈ T')) {F : Bond R → ℝ} {F' : Bond R' → ℝ}
    (hF : ∀ b b', Φ.Corr b b' → F' b' = F b) : ∑ b' ∈ T', F' b' = ∑ b ∈ T, F b := by
  have ex : ∀ b ∈ T, ∃ b', Φ.Corr b b' := fun b hb => Φ.exists_corr hR (hT b hb).1 (hT b hb).2
  choose g hg using ex
  symm
  refine Finset.sum_bij g (fun b hb => (hTT _ _ (hg b hb)).mp hb) (fun b hb c hc h => ?_)
    (fun b' hb' => ?_) fun b hb => (hF _ _ (hg b hb)).symm
  · have h1 := Φ.corr_symm (hg b hb)
    have h2 := Φ.corr_symm (hg c hc)
    rw [← h] at h2
    obtain ⟨_, _, j1⟩ := h1
    obtain ⟨_, _, j2⟩ := h2
    exact joins_unique hR j1 j2
  · obtain ⟨b, hb⟩ := Φ.symm.exists_corr hR' (hT' b' hb').1 (hT' b' hb').2
    have h : Φ.Corr b b' := Φ.symm.corr_symm hb
    have hbT : b ∈ T := (hTT _ _ h).mpr hb'
    refine ⟨b, hbT, ?_⟩
    obtain ⟨_, _, j1⟩ := hg b hbT
    obtain ⟨_, _, j2⟩ := h
    exact joins_unique hR' j1 j2

theorem mem_nbhd_iff (Φ : PatchIso y y' D r) (hr : r ≤ D) (k : ℕ)
    (a : {x // x ∈ ball y D}) :
    (Φ.e a).val ∈ neighbourhood (ball y' r) k ↔ a.val ∈ neighbourhood (ball y r) k := by
  rw [mem_nbhd, mem_nbhd]
  constructor
  · rintro ⟨w, hw, hd⟩
    have hwD : w ∈ ball y' D := mem_ball_mono hr hw
    refine ⟨(Φ.e.symm ⟨w, hwD⟩).val, ?_, ?_⟩
    · exact (Φ.mem _).mp (by simpa using hw)
    · rw [← Φ.dist, Φ.e.apply_symm_apply]
      exact hd
  · rintro ⟨w, hw, hd⟩
    refine ⟨(Φ.e ⟨w, mem_ball_mono hr hw⟩).val, (Φ.mem _).mpr hw, ?_⟩
    rw [Φ.dist]
    exact hd

end PatchIso

/-! ### The sharp test -/

/-- A bond with an end in a smaller square has both ends in a larger one. -/
theorem ends_mem_ball (hR : 3 ≤ R) {y : Site R R} {D : ℕ} {b : Bond R} {k : ℕ} (hk : k + 1 ≤ D)
    (h : siteDist b.1 y ≤ k ∨ siteDist b.tip y ≤ k) : b.1 ∈ ball y D ∧ b.tip ∈ ball y D := by
  have h1 := CompactPenaltyRegularity.siteDist_tip hR b
  have c := fun a a' : Site R R => Bg.PathGeometry.dist_comm a a'
  have t1 := Bg.PathGeometry.dist_triangle y b.1 b.tip
  have t2 := Bg.PathGeometry.dist_triangle y b.tip b.1
  rw [c b.tip b.1] at t2
  have c1 := c y b.1
  have c2 := c y b.tip
  constructor <;> refine mem_ball_of_dist ?_ <;> omega

omit [NeZero R'] in
private theorem touch_ends (hR : 3 ≤ R) {y : Site R R} {D r : ℕ} (hr : 2 * r + 2 ≤ D)
    {b : Bond R} (hb : b ∈ touchingBonds (ball y r)) : b.1 ∈ ball y D ∧ b.tip ∈ ball y D := by
  have h := SigmaModel.touching_dist hb
  refine ends_mem_ball hR (k := 2 * r + 1) hr (Or.inl ?_)
  rw [Bg.PathGeometry.dist_comm]
  exact h.1

theorem sharp_transport {d : Tests} {Cw dstar : ℝ} {ρ Dsw D r : ℕ} {high : Bool} {y : Site R R}
    {y' : Site R' R'} (Φ : PatchIso y y' D r) (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (hrD : 2 * r + ρ + 3 ≤ D) (hDsw : Dsw + d.rcut + 2 ≤ D)
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    {Δ' : Finset (Site R' R') → Config (Site R' R') 3 → Config (Site R' R') 3 → ℝ}
    {q q' : Config (Site R R) 3} {p p' : Config (Site R' R') 3}
    (hq : ∀ a, p (Φ.e a).val = q a.val) (hq' : ∀ a, p' (Φ.e a).val = q' a.val)
    (hΔ : (∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
          e.tip ∈ neighbourhood (ball y r) (ρ + 1) →
            chord q e ≤ d.τ / 2 ∧ chord q' e ≤ d.τ / 2) →
        (∀ e : Bond R', e.1 ∈ neighbourhood (ball y' r) (ρ + 1) →
          e.tip ∈ neighbourhood (ball y' r) (ρ + 1) →
            chord p e ≤ d.τ / 2 ∧ chord p' e ≤ d.τ / 2) →
        Δ (ball y r) q q' = Δ' (ball y' r) p p')
    (h : Sharp d Cw dstar ρ Dsw Δ high y r q q') :
    Sharp d Cw dstar ρ Dsw Δ' high y' r p p' := by
  have hrD' : r ≤ D := by omega
  have hsub : neighbourhood (ball y' r) (ρ + 1) ⊆ ball y' D := fun x hx =>
    mem_ball_mono (by omega) (nbhd_ball_subset y' r (ρ + 1) hx)
  -- bonds near the square, read from the image
  have hnear : ∀ e : Bond R', e.1 ∈ neighbourhood (ball y' r) (ρ + 1) →
      e.tip ∈ neighbourhood (ball y' r) (ρ + 1) →
        chord p e ≤ d.τ / 2 ∧ chord p' e ≤ d.τ / 2 := by
    intro e h1 h2
    obtain ⟨b, hb⟩ := Φ.symm.exists_corr hR' (hsub h1) (hsub h2)
    have hb' : Φ.Corr b e := Φ.symm.corr_symm hb
    obtain ⟨m1, m2, j⟩ := hb'
    have n1 : b.1 ∈ neighbourhood (ball y r) (ρ + 1) ∧
        b.tip ∈ neighbourhood (ball y r) (ρ + 1) := by
      rw [← Φ.mem_nbhd_iff hrD' (ρ + 1) ⟨_, m1⟩, ← Φ.mem_nbhd_iff hrD' (ρ + 1) ⟨_, m2⟩]
      rcases j with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
      · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
    rw [PatchIso.corr_chord ⟨m1, m2, j⟩ hq, PatchIso.corr_chord ⟨m1, m2, j⟩ hq']
    exact h.near b n1.1 n1.2
  -- the bonds which meet the square
  have htT : ∀ b b', Φ.Corr b b' →
      (b ∈ touchingBonds (ball y r) ↔ b' ∈ touchingBonds (ball y' r)) := by
    rintro b b' ⟨m1, m2, j⟩
    have h1 := Φ.mem ⟨_, m1⟩
    have h2 := Φ.mem ⟨_, m2⟩
    simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases j with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, h1, h2]
    · rw [e1, e2, h1, h2, or_comm]
  have htouch : ∀ {F : Bond R → ℝ} {F' : Bond R' → ℝ}, (∀ b b', Φ.Corr b b' → F' b' = F b) →
      ∑ b' ∈ touchingBonds (ball y' r), F' b' = ∑ b ∈ touchingBonds (ball y r), F b :=
    fun hF => Φ.sum_corr hR hR' (fun b hb => touch_ends hR (by omega) hb)
      (fun b hb => touch_ends hR' (by omega) hb) htT hF
  have hpre : ∀ e : Bond R', e ∈ touchingBonds (ball y' r) →
      ∃ b ∈ touchingBonds (ball y r), Φ.Corr b e := by
    intro e he
    have hm := touch_ends hR' (D := D) (by omega) he
    obtain ⟨b, hb⟩ := Φ.symm.exists_corr hR' hm.1 hm.2
    have hb' : Φ.Corr b e := Φ.symm.corr_symm hb
    exact ⟨b, (htT _ _ hb').mpr he, hb'⟩
  have c1 : ∀ b b', Φ.Corr b b' → chord p b' = chord q b := fun b b' hb =>
    PatchIso.corr_chord hb hq
  have c2 : ∀ b b', Φ.Corr b b' → chord p' b' = chord q' b := fun b b' hb =>
    PatchIso.corr_chord hb hq'
  have s1 : replacementPower p (ball y' r) = replacementPower q (ball y r) :=
    htouch fun b b' hb => by rw [c1 b b' hb]
  have s2 : replacementPower p' (ball y' r) = replacementPower q' (ball y r) :=
    htouch fun b b' hb => by rw [c2 b b' hb]
  refine ⟨hnear, fun e he => ?_, ?_, fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨b, hb, hbe⟩ := hpre e he
    rw [c1 _ _ hbe, c2 _ _ hbe]
    exact h.touched b hb
  · have s3 : penaltyChange d (ball y' r) p p' = penaltyChange d (ball y r) q q' := by
      unfold penaltyChange
      rw [htouch (F := fun b => d.B d.δ (chord q' b) - d.B d.δ (chord q b))]
      intro b b' hb
      rw [c1 b b' hb, c2 b b' hb]
    rw [s3, ← hΔ h.near hnear]
    exact h.drop
  · unfold replacementBalance
    rw [s1, s2]
    exact h.high_test hh
  · obtain ⟨htest, hrun⟩ := h.low_test hh
    refine ⟨?_, fun x' hx' => ?_⟩
    · rcases htest with hmax | hvar
      · refine Or.inl fun e he => ?_
        obtain ⟨b, hb, hbe⟩ := hpre e he
        rw [c2 _ _ hbe]
        exact hmax b hb
      · refine Or.inr ?_
        have hsum : ∀ {S : ℕ} [NeZero S] (u u' : Config (Site S S) 3) (P : Finset (Site S S)),
            localPowerVariation u u' P =
              ∑ e ∈ touchingBonds P, |chord u' e ^ Compact.p - chord u e ^ Compact.p| := by
          intro S _ u u' P
          unfold localPowerVariation touchingBonds
          rw [Finset.sum_filter]
        rw [hsum] at hvar ⊢
        rw [htouch (F := fun b => |chord q' b ^ Compact.p - chord q b ^ Compact.p|)]
        · exact hvar
        · intro b b' hb
          rw [c1 b b' hb, c2 b b' hb]
    · have hy : y ∈ ball y D := mem_ball_of_dist (by simp [siteDist])
      have hy' : y' ∈ ball y' D := mem_ball_of_dist (by simp [siteDist])
      have hxD : x' ∈ ball y' D := by
        refine mem_ball_of_dist ?_
        rw [Bg.PathGeometry.dist_comm]
        omega
      set x := Φ.e.symm ⟨x', hxD⟩ with hxdef
      have hxx : (Φ.e x).val = x' := by simp [x]
      have hxy : siteDist x.val y ≤ Dsw := by
        have := Φ.dist x ⟨y, hy⟩
        rw [hxx, Φ.centre hy] at this
        exact this ▸ hx'
      have key : d.Ezero p x' = d.Ezero q x.val := by
        have hends : ∀ {S : ℕ} [NeZero S] (hS : 3 ≤ S) (z o : Site S S) (b : Bond S),
            siteDist z o ≤ Dsw → bondDistance z b ≤ d.rcut →
              b.1 ∈ ball o D ∧ b.tip ∈ ball o D := by
          intro S _ hS z o b hz hb
          refine ends_mem_ball hS (k := Dsw + d.rcut) (by omega) ?_
          have c := fun a a' : Site S S => Bg.PathGeometry.dist_comm a a'
          rcases min_le_iff.mp hb with h | h
          · have t := Bg.PathGeometry.dist_triangle b.1 z o
            rw [c b.1 z] at t
            exact Or.inl (by omega)
          · have t := Bg.PathGeometry.dist_triangle b.tip z o
            rw [c b.tip z] at t
            exact Or.inr (by omega)
        have hE : ∀ {S : ℕ} [NeZero S] (u : Config (Site S S) 3) (z : Site S S), d.Ezero u z =
            ∑ b ∈ Finset.univ.filter (fun b => bondDistance z b ≤ d.rcut),
              Real.exp (-d.rate * bondDistance z b) * chord u b ^ Compact.p *
                (1 - d.chordCut.f (chord u b)) := by
          intro S _ u z
          unfold Tests.Ezero
          rw [Finset.sum_filter]
        have hbd : ∀ b b', Φ.Corr b b' → bondDistance x' b' = bondDistance x.val b := by
          intro b b' hb
          exact PatchIso.corr_value hb
            (fun a c => min (siteDist x.val a) (siteDist x.val c))
            (fun a c => min (siteDist x' a) (siteDist x' c)) (fun _ _ => min_comm _ _)
            fun a c => by rw [← hxx, Φ.dist, Φ.dist]
        rw [hE, hE]
        refine Φ.sum_corr hR hR' (fun b hb => ?_) (fun b hb => ?_) (fun b b' hb => ?_)
          fun b b' hb => ?_
        · exact hends hR x.val y b hxy (Finset.mem_filter.mp hb).2
        · exact hends hR' x' y' b hx' (Finset.mem_filter.mp hb).2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbd b b' hb]
        · rw [hbd b b' hb, c1 b b' hb]
      rw [key]
      exact hrun _ hxy

/-! ### The weights of two centres -/

/-- The sites which the sharp test of `(y, r)` reads. -/
@[expose] def patchSites (y : Site R R) (D r : ℕ) :
    {x // x ∈ ball y D} ⊕ {x // x ∈ ball y r} → Site R R ⊕ Site R R :=
  Sum.map Subtype.val Subtype.val

omit [NeZero R] in
theorem patchSites_injective (y : Site R R) (D r : ℕ) : Function.Injective (patchSites y D r) :=
  Subtype.val_injective.sumMap Subtype.val_injective

/-- Sharp tests of two centres with isometric patches give the same smoothed weight. -/
theorem weight_sharp_eq {d : Tests} {Cw dstar a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {ρ Dsw D r : ℕ} {high : Bool} {y : Site R R} {y' : Site R' R'} (Φ : PatchIso y y' D r)
    (hR : 3 ≤ R) (hR' : 3 ≤ R') (hrD : 2 * r + ρ + 3 ≤ D) (hDsw : Dsw + d.rcut + 2 ≤ D)
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    {Δ' : Finset (Site R' R') → Config (Site R' R') 3 → Config (Site R' R') 3 → ℝ}
    (hK : MeasurableSet (sharpSet d Cw dstar ρ Dsw Δ high y r))
    (hK' : MeasurableSet (sharpSet d Cw dstar ρ Dsw Δ' high y' r))
    (hread : ∀ P Q, P ∘ patchSites y D r = Q ∘ patchSites y D r →
      (P ∈ sharpSet d Cw dstar ρ Dsw Δ high y r ↔ Q ∈ sharpSet d Cw dstar ρ Dsw Δ high y r))
    (hread' : ∀ P Q, P ∘ patchSites y' D r = Q ∘ patchSites y' D r →
      (P ∈ sharpSet d Cw dstar ρ Dsw Δ' high y' r ↔
        Q ∈ sharpSet d Cw dstar ρ Dsw Δ' high y' r))
    (hΔ : ∀ (q q' : Config (Site R R) 3) (p p' : Config (Site R' R') 3),
      (∀ a, p (Φ.e a).val = q a.val) → (∀ a, p' (Φ.e a).val = q' a.val) →
      (∀ x ∉ ball y r, q' x = q x) → (∀ x ∉ ball y' r, p' x = p x) →
      (∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
        e.tip ∈ neighbourhood (ball y r) (ρ + 1) →
          chord q e ≤ d.τ / 2 ∧ chord q' e ≤ d.τ / 2) →
      (∀ e : Bond R', e.1 ∈ neighbourhood (ball y' r) (ρ + 1) →
        e.tip ∈ neighbourhood (ball y' r) (ρ + 1) →
          chord p e ≤ d.τ / 2 ∧ chord p' e ≤ d.τ / 2) →
      Δ (ball y r) q q' = Δ' (ball y' r) p p')
    {z : Config (Site R R ⊕ Site R R) 3} {z' : Config (Site R' R' ⊕ Site R' R') 3}
    (h1 : ∀ a, z' (.inl (Φ.e a).val) = z (.inl a.val))
    (h2 : ∀ a, a.val ∈ ball y r → z' (.inr (Φ.e a).val) = z (.inr a.val)) :
    weight a (sharpSet d Cw dstar ρ Dsw Δ high y r) z =
      weight a (sharpSet d Cw dstar ρ Dsw Δ' high y' r) z' := by
  have hrD' : r ≤ D := by omega
  let inner : {x // x ∈ ball y r} → {x // x ∈ ball y' r} := fun c =>
    ⟨(Φ.e ⟨c.val, mem_ball_mono hrD' c.2⟩).val, (Φ.mem _).mpr c.2⟩
  have hinner : Function.Injective inner := by
    intro c c' h
    have := Φ.e.injective (Subtype.ext (Subtype.mk.inj h))
    exact Subtype.ext (Subtype.mk.inj this)
  let ι' := patchSites y' D r ∘ Sum.map Φ.e inner
  have hι' : Function.Injective ι' :=
    (patchSites_injective y' D r).comp (Φ.e.injective.sumMap hinner)
  -- the second set reads the images only
  have hsurj : Function.Surjective (Sum.map Φ.e inner) := by
    rintro (b | b)
    · exact ⟨.inl (Φ.e.symm b), by simp⟩
    · have hb : b.val ∈ ball y' D := mem_ball_mono hrD' b.2
      have hc : (Φ.e.symm ⟨b.val, hb⟩).val ∈ ball y r :=
        (Φ.mem _).mp (by rw [Φ.e.apply_symm_apply]; exact b.2)
      refine ⟨.inr ⟨_, hc⟩, ?_⟩
      simp [inner]
  have hcomp : ∀ P Q : Config (Site R' R' ⊕ Site R' R') 3, P ∘ ι' = Q ∘ ι' →
      P ∘ patchSites y' D r = Q ∘ patchSites y' D r := fun P Q h =>
    hsurj.injective_comp_right (by simpa only [Function.comp_assoc] using h)
  have htr : ∀ (P : Config (Site R R ⊕ Site R R) 3) (Q : Config (Site R' R' ⊕ Site R' R') 3),
      P ∘ patchSites y D r = Q ∘ ι' →
      (P ∈ sharpSet d Cw dstar ρ Dsw Δ high y r ↔
        Q ∈ sharpSet d Cw dstar ρ Dsw Δ' high y' r) := by
    intro P Q hPQ
    have e1 : ∀ c, (replaceOn (ball y' r) Q).1 (Φ.e c).val = (replaceOn (ball y r) P).1 c.val :=
      fun c => (congrFun hPQ (.inl c)).symm
    have e2 : ∀ c, (replaceOn (ball y' r) Q).2 (Φ.e c).val = (replaceOn (ball y r) P).2 c.val := by
      intro c
      by_cases hc : c.val ∈ ball y r
      · have hc' := (Φ.mem c).mpr hc
        simp only [replaceOn, hc, hc', ite_true]
        exact (congrFun hPQ (.inr ⟨c.val, hc⟩)).symm
      · have hc' := mt (Φ.mem c).mp hc
        simp only [replaceOn, hc, hc', ite_false]
        exact (congrFun hPQ (.inl c)).symm
    have o1 := replaceOn_off (ball y r) P
    have o2 := replaceOn_off (ball y' r) Q
    constructor
    · intro h
      exact sharp_transport Φ hR hR' hrD hDsw e1 e2
        (fun n n' => hΔ _ _ _ _ e1 e2 o1 o2 n n') h
    · intro h
      have f1 : ∀ c, (replaceOn (ball y r) P).1 (Φ.symm.e c).val =
          (replaceOn (ball y' r) Q).1 c.val := fun c => by
        have := e1 (Φ.e.symm c)
        rw [Φ.e.apply_symm_apply] at this
        exact this.symm
      have f2 : ∀ c, (replaceOn (ball y r) P).2 (Φ.symm.e c).val =
          (replaceOn (ball y' r) Q).2 c.val := fun c => by
        have := e2 (Φ.e.symm c)
        rw [Φ.e.apply_symm_apply] at this
        exact this.symm
      exact sharp_transport Φ.symm hR' hR hrD hDsw f1 f2
        (fun n n' => (hΔ _ _ _ _ e1 e2 o1 o2 n' n).symm) h
  refine weight_relabel (by norm_num) ha ha1 (patchSites_injective y D r) hι' hK hK' hread
    (fun P Q h => hread' P Q (hcomp P Q h)) htr ?_
  funext c
  rcases c with c | c
  · exact (h1 c).symm
  · exact (h2 ⟨c.val, mem_ball_mono hrD' c.2⟩ c.2).symm

end SigmaModel.CompactReplacementWeights
