module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Candidate
public import SigmaModel.Proofs.Moves.InitialSelectors.Mixture
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry
public import SigmaModel.Proofs.Ends.Terminal

/-!
# CompactTerminalSelectors: the selector of one bond

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).
The construction of P2:L1651-1754 without observation maps: one bond chooses uniformly among the
ordinary flows at its two ends and the mass flows at the nearby sites. An ordinary flow carries
the switch of P2:L1706-1716.
-/

public section

open MeasureTheory Set SigmaModel.Compact

namespace SigmaModel.CompactTerminalSelectors

variable {R n : ℕ} [NeZero R]

/-! ### The candidates -/

/-- The two ends of a bond. -/
@[expose] def bondEnds (e : Bond R) : Finset (Site R R) := {e.1, e.tip}

/-- How far the mass flows are placed from the bond. -/
@[expose] def Par.highRad (P : Par) (Dsw : ℕ) : ℕ := Dsw + 2 * P.k + 2

/-- The radius of the moving set around the bond. -/
@[expose] def Par.movingRad (P : Par) (Dsw : ℕ) : ℕ := Dsw + 4 * P.k + 2

/-- The radius of the patch around the bond. -/
@[expose] def Par.patchRad (P : Par) (d : Tests) (Dsw : ℕ) : ℕ :=
  Dsw + 10 * P.k + P.r + 4 * d.rcut + 10

/-- The sites where the switch looks for a large truncated sum. -/
@[expose] def switchSites (Dsw : ℕ) (e : Bond R) : Finset (Site R R) :=
  neighbourhood (bondEnds e) (Dsw + 1)

/-- The labels of the candidates of one bond. -/
abbrev Idx (P : Par) (Dsw : ℕ) (e : Bond R) : Type :=
  ↥(bondEnds e) ⊕ ↥(neighbourhood (bondEnds e) (P.highRad Dsw))

variable {P : Par} {Dsw : ℕ} {e : Bond R}

/-- Whether the candidate is a mass flow. -/
@[expose] def idxHigh : Idx P Dsw e → Bool := Sum.elim (fun _ => false) fun _ => true

/-- The site of the candidate. -/
@[expose] def idxSite : Idx P Dsw e → Site R R := Sum.elim (fun y => y.1) fun y => y.1

/-- The sites of the switch of the candidate. -/
@[expose] def idxSwitch : Idx P Dsw e → Finset (Site R R) :=
  Sum.elim (fun _ => switchSites Dsw e) fun _ => ∅

/-- One candidate flow of a bond. -/
@[expose] noncomputable def candRule (P : Par) (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (base : Sph n)
    (Dsw : ℕ) (e : Bond R) (i : Idx P Dsw e) :
    MoveRule (Site R R) Empty (Site R R) id noObs n :=
  flowRule hn P (idxHigh i) (idxSite i) e.1 (neighbourhood (bondEnds e) (P.movingRad Dsw))
    (neighbourhood (bondEnds e) (P.patchRad d Dsw))
    (candWeight P hn d Δ base (idxHigh i) (idxSite i) (idxSwitch i))

/-- The selector of a bond. -/
@[expose] noncomputable def bondSel (P : Par) (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (base : Sph n)
    (Dsw : ℕ) (e : Bond R) :
    MoveRule (Site R R) Empty (Site R R) id noObs n :=
  MovesMixture.mixture (candRule P hn d Δ base Dsw e) e.1
    (neighbourhood (bondEnds e) (P.movingRad Dsw))
    (neighbourhood (bondEnds e) (P.patchRad d Dsw))

/-! ### Geometry -/

omit [NeZero R] in
theorem fst_mem_ends (e : Bond R) : e.1 ∈ bondEnds e := Finset.mem_insert_self _ _

theorem idx_near (i : Idx P Dsw e) :
    ∃ a ∈ bondEnds e, siteDist (idxSite i) a ≤ P.highRad Dsw := by
  rcases i with y | y
  · refine ⟨y.1, y.2, ?_⟩
    change siteDist y.1 y.1 ≤ _
    simp [siteDist]
  · exact MovesMixture.mem_nbhd.mp y.2

theorem idx_switch_subset (i : Idx P Dsw e) : idxSwitch i ⊆ switchSites Dsw e := by
  rcases i with y | y
  · exact Finset.Subset.refl _
  · exact Finset.empty_subset _

theorem mem_moving_of (hP : P.Radii) {high : Bool} {y : Site R R}
    (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) (x : Site R R)
    (hx : siteMaxDist x y < P.radius high) :
    x ∈ neighbourhood (bondEnds e) (P.movingRad Dsw) := by
  obtain ⟨a, ha, h⟩ := hy
  refine MovesMixture.mem_nbhd.mpr ⟨a, ha, ?_⟩
  have h1 := MovesMixture.siteDist_le_two_mul x y
  have h2 := Bg.PathGeometry.dist_triangle x y a
  have h3 := P.radius_le hP high
  unfold Par.movingRad
  unfold Par.highRad at h
  omega

theorem moving_subset_patch (d : Tests) :
    neighbourhood (bondEnds e) (P.movingRad Dsw) ⊆
      neighbourhood (bondEnds e) (P.patchRad d Dsw) := by
  refine nbhd_mono ?_
  unfold Par.movingRad Par.patchRad
  omega

theorem readSet_subset_patch (d : Tests) {y : Site R R}
    (hy : ∃ a ∈ bondEnds e, siteDist y a ≤ P.highRad Dsw) :
    P.readSet y ⊆ neighbourhood (bondEnds e) (P.patchRad d Dsw) := by
  intro x hx
  obtain ⟨a, ha, h⟩ := hy
  obtain ⟨z, hz, h1⟩ := MovesMixture.mem_nbhd.mp hx
  rw [CompactPass.mem_ball_iff] at hz
  refine MovesMixture.mem_nbhd.mpr ⟨a, ha, ?_⟩
  have h2 := MovesMixture.siteDist_le_two_mul y z
  have h3 := Bg.PathGeometry.dist_triangle x z a
  have h4 := Bg.PathGeometry.dist_triangle z y a
  rw [MovesMixture.siteDist_comm' z y] at h4
  unfold Par.patchRad
  unfold Par.highRad at h
  omega

theorem switchRead_subset_patch (d : Tests) {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) :
    switchRead d I ⊆ neighbourhood (bondEnds e) (P.patchRad d Dsw) := by
  intro x hx
  obtain ⟨z, hz, h1⟩ := MovesMixture.mem_nbhd.mp hx
  obtain ⟨a, ha, h2⟩ := MovesMixture.mem_nbhd.mp (hI hz)
  refine MovesMixture.mem_nbhd.mpr ⟨a, ha, ?_⟩
  have h3 := Bg.PathGeometry.dist_triangle x z a
  unfold Par.patchRad
  omega

theorem nbhd_subset_ball (e : Bond R) (hR : 3 ≤ R) {s m : ℕ} (hm : s + 1 ≤ m) :
    neighbourhood (bondEnds e) s ⊆ ball e.1 m := by
  intro x hx
  obtain ⟨a, ha, h⟩ := MovesMixture.mem_nbhd.mp hx
  rw [CompactPass.mem_ball_iff, MovesMixture.siteMaxDist_comm']
  refine (MovesMixture.siteMaxDist_le_siteDist _ _).trans ?_
  have h1 := Bg.PathGeometry.dist_triangle x a e.1
  have h2 : siteDist a e.1 ≤ 1 := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [siteDist]
    · rw [Finset.mem_singleton] at ha
      subst ha
      rw [MovesMixture.siteDist_comm']
      exact (siteDist_ends hR e).le
  omega

theorem ball_one_subset_patch (d : Tests) (e : Bond R) :
    ball e.1 1 ⊆ neighbourhood (bondEnds e) (P.patchRad d Dsw) := by
  intro x hx
  rw [CompactPass.mem_ball_iff] at hx
  refine MovesMixture.mem_nbhd.mpr ⟨e.1, fst_mem_ends e, ?_⟩
  have h1 := MovesMixture.siteDist_le_two_mul x e.1
  rw [MovesMixture.siteMaxDist_comm'] at h1
  unfold Par.patchRad
  omega

theorem cutoff_subset_patch (d : Tests) (e : Bond R) (x : Site R R)
    (h : (ball x (d.rcut + 1) ∩ neighbourhood (bondEnds e) (P.movingRad Dsw)).Nonempty) :
    ball x (d.rcut + 1) ⊆ neighbourhood (bondEnds e) (P.patchRad d Dsw) := by
  obtain ⟨z, hz⟩ := h
  rw [Finset.mem_inter, CompactPass.mem_ball_iff] at hz
  obtain ⟨a, ha, h1⟩ := MovesMixture.mem_nbhd.mp hz.2
  intro w hw
  rw [CompactPass.mem_ball_iff] at hw
  refine MovesMixture.mem_nbhd.mpr ⟨a, ha, ?_⟩
  have h2 := MovesMixture.siteDist_le_two_mul w z
  have h3 := MovesMixture.siteMaxDist_triangle w x z
  rw [MovesMixture.siteMaxDist_comm' w x] at h3
  have h4 := Bg.PathGeometry.dist_triangle w z a
  unfold Par.patchRad
  unfold Par.movingRad at h1
  omega

/-! ### Cardinalities -/

theorem card_nbhd_ends_le (e : Bond R) (s : ℕ) :
    (neighbourhood (bondEnds e) s).card ≤ 2 * (2 * s + 1) ^ 2 := by
  have hsub : neighbourhood (bondEnds e) s ⊆
      neighbourhood {e.1} s ∪ neighbourhood {e.tip} s := by
    intro x hx
    obtain ⟨a, ha, h⟩ := MovesMixture.mem_nbhd.mp hx
    rw [Finset.mem_union]
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact .inl (MovesMixture.mem_nbhd.mpr ⟨_, Finset.mem_singleton_self _, h⟩)
    · rw [Finset.mem_singleton] at ha
      subst ha
      exact .inr (MovesMixture.mem_nbhd.mpr ⟨_, Finset.mem_singleton_self _, h⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := card_nbhd_le e.1 s
  have h2 := card_nbhd_le e.tip s
  omega

theorem card_idx_le (P : Par) (Dsw : ℕ) (e : Bond R) :
    Fintype.card (Idx P Dsw e) ≤ 2 + 2 * (2 * P.highRad Dsw + 1) ^ 2 := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  exact Nat.add_le_add Finset.card_le_two (card_nbhd_ends_le e _)

theorem card_switchRead_le (d : Tests) {I : Finset (Site R R)} (hI : I ⊆ switchSites Dsw e) :
    (switchRead d I).card ≤ 2 * (2 * (Dsw + d.rcut + 3) + 1) ^ 2 := by
  refine (Finset.card_le_card fun x hx => ?_).trans (card_nbhd_ends_le e _)
  obtain ⟨z, hz, h1⟩ := MovesMixture.mem_nbhd.mp hx
  obtain ⟨a, ha, h2⟩ := MovesMixture.mem_nbhd.mp (hI hz)
  refine MovesMixture.mem_nbhd.mpr ⟨a, ha, ?_⟩
  have h3 := Bg.PathGeometry.dist_triangle x z a
  omega

end SigmaModel.CompactTerminalSelectors
