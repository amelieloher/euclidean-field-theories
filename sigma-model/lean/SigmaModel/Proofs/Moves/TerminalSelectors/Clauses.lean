module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Rule

/-!
# CompactTerminalSelectors: the clauses of `TerminalSelectors`

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536). The bond selectors of one torus
are selectors with all the certificates of P2:L1519-1536, for one choice of the constants.
-/

public section

open MeasureTheory Set SigmaModel.Compact

namespace SigmaModel.CompactTerminalSelectors

variable {R n : ℕ} [NeZero R]

/-- A set of directions of measure at least `m₀` which pass the computed test of the flow at `y`
at all fields near `q`. -/
@[expose] def Passes (P : Par) (hn : 3 ≤ n) (d : Tests)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) (high : Bool)
    (y : Site R R) (q : Config (Site R R) n) (m₀ : ℝ) : Prop :=
  ∃ good : Set (Sph n), (MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good) ∧
    ∀ z ∈ good, ∀ p : Config (Site R R) n,
      (∀ x ∈ P.readSet y, ‖(p x : Amb n) - q x‖ ≤ P.w) → P.Good hn d Δ high y p z

/-- The facts on the computed and the exact tests which the selectors of one torus use. -/
structure Tested (P : Par) (hn : 3 ≤ n) (d : Tests) (U : Config (Site R R) n → ℝ)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ)
    (Cflow hpath m₀ : ℝ) : Prop where
  switch_lip : ∃ E : ℝ, (∀ x (q q' : Config (Site R R) n),
    (∀ a ∈ switchSet d x, ‖(q a : Amb n) - q' a‖ ≤ P.w) →
      |ezeroPair d x q - ezeroPair d x q'| ≤ E) ∧ E ≤ d.T / 4
  flow_move : ∀ high, (Real.exp (2 * |P.time high|) + 1) * P.w ≤ d.τ / 96
  weak : ∀ (high : Bool) (y : Site R R) (I : Finset (Site R R)) (q : Config (Site R R) n)
    (z : Sph n), q ∈ chart d.τ → Supported P hn d Δ high y I q z →
      WeakConclusion P hn d U Cflow hpath high y z q
  low : ∀ q ∈ endpointRunning (n := n) (R := R) d, ∀ e : Bond R, 2 * d.δ ≤ chord q e →
    Passes P hn d Δ false e.1 q m₀
  high : ∀ q ∈ endpointRunning (n := n) (R := R) d, ∀ x, 3 * d.T < weightedEnergy d.rate q x →
    ∃ y ∈ ball x P.k, Passes P hn d Δ true y q m₀

section

variable {P : Par} {d : Tests} {U : Config (Site R R) n → ℝ}
  {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
  {C CG c agr : ℝ} {s : ℕ} (S : Setup P d U Δ C CG c agr s) {Cflow hpath m₀ : ℝ}
  (T : Tested P S.dim d U Δ Cflow hpath m₀) (base : Sph n) {Dsw : ℕ}

include T

theorem supported_cand (e : Bond R) (i : Idx P Dsw e)
    (r : Config (Site R R) n × Config Empty n) (z : Sph n)
    (h : (r, (z : (candRule P S.dim d Δ base Dsw e i).Mark)) ∈
      (candRule P S.dim d Δ base Dsw e i).support) :
    Supported P S.dim d Δ (idxHigh i) (idxSite i) (idxSwitch i) r.1 z := by
  obtain ⟨E, hE, hET⟩ := T.switch_lip
  exact supported_of_mem_support S base (idxHigh i) (idxSite i) (idxSwitch i) hE hET h

theorem chordMargin_candRule (e : Bond R) (i : Idx P Dsw e) :
    (candRule P S.dim d Δ base Dsw e i).ChordMargin d.τ :=
  chordMargin_cand S base (idxHigh i) (idxSite i) (idxSwitch i) (T.flow_move _)
    (supported_cand S T base e i)

theorem weak_cand (e : Bond R) (i : Idx P Dsw e) (q : Config (Site R R) n) (z : Sph n)
    (hq : q ∈ chart d.τ) (h : Supported P S.dim d Δ (idxHigh i) (idxSite i) (idxSwitch i) q z) :
    WeakConclusion P S.dim d U Cflow hpath (idxHigh i) (idxSite i) z q :=
  T.weak _ _ _ q z hq h

theorem descends_candRule (e : Bond R) (i : Idx P Dsw e) :
    (candRule P S.dim d Δ base Dsw e i).Descends (spinEnergy d U ∘ Prod.fst)
      {r | r.1 ∈ chart d.τ} (hpath / 2) :=
  descends_cand S base (idxHigh i) (idxSite i) (idxSwitch i) (supported_cand S T base e i)
    (chordMargin_candRule S T base e i) (weak_cand S T e i)

theorem pathDescent_candRule (e : Bond R) (i : Idx P Dsw e) {B : ℝ} (hB : Cflow ≤ B)
    (hb : 0 ≤ P.b) :
    (candRule P S.dim d Δ base Dsw e i).PathDescent (spinEnergy d U ∘ Prod.fst)
      {r | r.1 ∈ chart d.τ} P.b B hpath :=
  pathDescent_cand S base (idxHigh i) (idxSite i) (idxSwitch i) (supported_cand S T base e i)
    (chordMargin_candRule S T base e i) (weak_cand S T e i) hB hb

theorem spinMoves_candRule (e : Bond R) (i : Idx P Dsw e) {kf : ℕ} (hkf : P.k ≤ kf)
    (hrate : 0 ≤ d.rate) :
    (candRule P S.dim d Δ base Dsw e i).SpinMoves d U kf Dsw (hpath / 2) true := by
  refine spinMoves_cand S base (idxHigh i) (idxSite i) (idxSwitch i)
    (supported_cand S T base e i) (weak_cand S T e i) hkf ?_ hrate fun hl x hx => ?_
  · have h := idx_near i
    obtain ⟨a, ha, h⟩ := h
    refine MovesMixture.mem_nbhd.mpr ⟨a, ha, h.trans ?_⟩
    unfold Par.highRad Par.movingRad
    omega
  · rcases i with y | y
    · change x ∈ switchSites Dsw e
      change siteDist x y.1 ≤ Dsw at hx
      refine MovesMixture.mem_nbhd.mpr ⟨y.1, y.2, ?_⟩
      omega
    · exact Bool.noConfusion hl

/-! ### The mass -/

theorem mass_candRule_low (e : Bond R) (q : Config (Site R R) n)
    (r : Config (Site R R) n × Config Empty n) (hr : r.1 = q)
    (hq : q ∈ endpointRunning d) (he : 2 * d.δ ≤ chord q e)
    (hsw : 1 / 2 ≤ switchWeight P.w d base (switchSites Dsw e) q) :
    1 / 2 * m₀ ≤
      (candRule P S.dim d Δ base Dsw e (.inl ⟨e.1, fst_mem_ends e⟩)).mass r := by
  subst hr
  obtain ⟨good, hgood, hall⟩ := T.low _ hq e he
  exact mass_cand S base false e.1 (switchSites Dsw e) hgood hall (by norm_num) hsw

theorem mass_bondSel (e : Bond R) (r : Config (Site R R) n × Config Empty n)
    (hq : r.1 ∈ endpointRunning d) (he : 2 * d.δ ≤ chord r.1 e) (hm₀ : 0 ≤ m₀) :
    ((2 + 2 * (2 * P.highRad Dsw + 1) ^ 2 : ℕ) : ℝ)⁻¹ * (m₀ / 2) ≤
      (bondSel P S.dim d Δ base Dsw e).mass r := by
  have hn0 : 0 < n := by have := S.dim; omega
  have hsel : ∀ i, (candRule P S.dim d Δ base Dsw e i).IsSelector := fun i =>
    isSelector_flowRule _ _ _ _ (measurable_candWeight S base _ _ _)
      (candWeight_nonneg S base _ _ _)
  have hle : ∀ i r (z : (candRule P S.dim d Δ base Dsw e i).Mark),
      (candRule P S.dim d Δ base Dsw e i).fail (r, z) ≤ 1 := fun i r z =>
    candWeight_le_one S base _ _ _ _ _
  have key : ∃ i : Idx P Dsw e, m₀ / 2 ≤ (candRule P S.dim d Δ base Dsw e i).mass r := by
    by_cases hsw : 1 / 2 ≤ switchWeight P.w d base (switchSites Dsw e) r.1
    · have h := mass_candRule_low S T base e r.1 r rfl hq he hsw
      exact ⟨_, le_trans (by linarith) h⟩
    · obtain ⟨E, hE, hET⟩ := T.switch_lip
      have h1 : ∃ x ∈ switchSites Dsw e, 3 * d.T < ezeroPair d x r.1 := by
        by_contra h
        push Not at h
        have h2 := switchWeight_eq_one (base := base) hn0 S.w_pos S.w_le_one hE hET h
        exact hsw (by rw [h2]; norm_num)
      obtain ⟨x, hx, h1⟩ := h1
      rw [← ezero_eq S.side] at h1
      obtain ⟨y, hy, good, hgood, hall⟩ := T.high _ hq x (h1.trans_le (ezero_le d _ x))
      have hym : y ∈ neighbourhood (bondEnds e) (P.highRad Dsw) := by
        obtain ⟨a, ha, h2⟩ := MovesMixture.mem_nbhd.mp hx
        refine MovesMixture.mem_nbhd.mpr ⟨a, ha, ?_⟩
        rw [CompactPass.mem_ball_iff] at hy
        have h3 := MovesMixture.siteDist_le_two_mul x y
        have h4 := Bg.PathGeometry.dist_triangle y x a
        rw [MovesMixture.siteDist_comm' y x] at h4
        unfold Par.highRad
        omega
      refine ⟨.inr ⟨y, hym⟩, ?_⟩
      have h5 : switchWeight P.w d base ∅ r.1 = 1 :=
        switchWeight_eq_one hn0 S.w_pos S.w_le_one hE hET fun x hx =>
          absurd hx (Finset.notMem_empty x)
      have h6 := mass_cand S base true y ∅ (centre := e.1)
        (moving := neighbourhood (bondEnds e) (P.movingRad Dsw))
        (patch := neighbourhood (bondEnds e) (P.patchRad d Dsw)) hgood hall zero_le_one h5.ge
      rw [one_mul] at h6
      exact le_trans (by linarith) h6
  obtain ⟨i, hi⟩ := key
  refine le_trans ?_ (MovesMixture.le_mixture_mass hsel hle r i hi)
  have hpos : (0 : ℝ) < Fintype.card (Idx P Dsw e) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hpos (by exact_mod_cast card_idx_le P Dsw e)) (by linarith)

end

/-! ### All the clauses -/

/-- The bond selectors satisfy every clause, for constants large enough. -/
theorem terminalSelectors_bondSel {P : Par} {d : Tests} {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    {C CG c agr : ℝ} {s : ℕ} (S : Setup P d U Δ C CG c agr s) {Cflow hpath m₀ : ℝ}
    (T : Tested P S.dim d U Δ Cflow hpath m₀) (base : Sph n) {Dsw : ℕ} (cut : PassProfile 1 2)
    (a₂ : ℝ) {B mmin T₁ : ℝ} {k kf D : ℕ} (hrate : 0 ≤ d.rate) (hm₀ : 0 ≤ m₀)
    (hk : k = P.movingRad Dsw + 1) (hkf : P.k ≤ kf) (hD : P.patchRad d Dsw + 1 ≤ D)
    (hB : 1 ≤ B) (hb : 1 ≤ P.b) (hCflow : Cflow ≤ B) (hover : ((2 * (4 * k + 1) ^ 2 : ℕ) : ℝ) ≤ B)
    (hmmin : mmin ≤ ((2 + 2 * (2 * P.highRad Dsw + 1) ^ 2 : ℕ) : ℝ)⁻¹ * (m₀ / 2))
    (htime : ∀ high, 0 ≤ P.time high ∧ P.time high ≤ T₁ ∧ 2 * P.time high ≤ B)
    (hjet : ∀ (high : Bool) (y : Site R R) (t : ℝ) (z : Sph n), |t| ≤ T₁ →
      smoothBound (fun r x => (stateMap (flowPair S.dim P high y t z) r x : Amb n)) 10 B)
    (hjac : ∀ (high : Bool) (y : Site R R) (t : ℝ) (z : Sph n), |t| ≤ T₁ → ∀ q,
      B⁻¹ ≤ areaJac (stateMap (flowPair S.dim P high y t z)) q ∧
        areaJac (stateMap (flowPair S.dim P high y t z)) q ≤ B)
    (hjets : ∀ m : ℕ, ∃ E : ℝ, ∀ (high : Bool) (y : Site R R) (t : ℝ) (z : Sph n), |t| ≤ T₁ →
      smoothBound (fun r x => (stateMap (flowPair S.dim P high y t z) r x : Amb n)) m E)
    (hw9 : ∀ (e : Bond R) (i : Idx P Dsw e) (z : Sph n),
      smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
        candWeight P S.dim d Δ base (idxHigh i) (idxSite i) (idxSwitch i)
          (fun x => r (.inl x)) z) 9 (B * P.b ^ B))
    (hwm : ∀ (e : Bond R) (i : Idx P Dsw e) (m : ℕ), ∃ E : ℝ, ∀ z : Sph n,
      smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
        candWeight P S.dim d Δ base (idxHigh i) (idxSite i) (idxSwitch i)
          (fun x => r (.inl x)) z) m E) :
    TerminalSelectors d U cut a₂ P.b B (hpath / 2) hpath mmin k kf D Dsw true
      (bondSel P S.dim d Δ base Dsw) := by
  have hsub : ∀ e : Bond R, neighbourhood (bondEnds e) (P.movingRad Dsw) ⊆ ball e.1 k :=
    fun e => nbhd_subset_ball e S.side hk.ge
  refine ⟨fun e => ?_, fun e => ?_, fun x => ?_⟩
  · have : Nonempty (Idx P Dsw e) := ⟨.inl ⟨e.1, fst_mem_ends e⟩⟩
    have hsel : ∀ i, (candRule P S.dim d Δ base Dsw e i).IsSelector := fun i =>
      isSelector_flowRule _ _ _ _ (measurable_candWeight S base _ _ _)
        (candWeight_nonneg S base _ _ _)
    refine ⟨MovesMixture.isSelector_mixture hsel, ?_, ?_, ?_, ?_, ?_, rfl, ?_, hsub e,
      nbhd_subset_ball e S.side hD, ?_, ball_one_subset_patch d e, ?_⟩
    · refine MovesMixture.local_mixture (moving_subset_patch d) (fun i => ?_)
        (fun _ => Finset.Subset.refl _) fun _ => Finset.Subset.refl _
      refine local_flowRule _ _ _ _ S.radii (moving_subset_patch d)
        (mem_moving_of S.radii (idx_near i)) fun q q' h z => ?_
      exact candWeight_congr base _ _ _ S.dim
        (fun a ha => h a (readSet_subset_patch d (idx_near i) ha))
        (fun a ha => h a (switchRead_subset_patch d (idx_switch_subset i) ha)) z
    · exact MovesMixture.blockMaps_mixture fun i => blockMaps_flowRule _ _ _ _
    · exact MovesMixture.rotationEquivariant_mixture
        (fun _ => inferInstanceAs (BorelSpace (Sph n)))
        fun i => rotationEquivariant_flowRule _ _ _ _ (candWeight_rot S base _ _ _)
    · refine MovesMixture.smoothMaps_mixture fun i => ?_
      refine smoothMaps_flowRule _ _ _ _ (T := T₁) ?_ (fun t z ht => hjet _ _ t z ht)
        (fun t z ht => hjac _ _ t z ht) fun m => ?_
      · rw [abs_of_nonneg (htime _).1]
        exact (htime _).2.1
      · obtain ⟨E, hE⟩ := hjets m
        exact ⟨E, fun t z ht => hE _ _ t z ht⟩
    · exact MovesMixture.weightBounds_mixture hb hB fun i =>
        weightBounds_flowRule _ _ _ _ hB hb (candWeight_le_one S base _ _ _) (hw9 e i)
          (hwm e i)
    · exact ⟨e.1, MovesMixture.mem_nbhd.mpr ⟨e.1, fst_mem_ends e, by simp [siteDist]⟩⟩
    · intro x hx
      exact MovesMixture.mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
    · intro Q hQ h
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hQ
      exact cutoff_subset_patch d e x h
  · refine ⟨MovesMixture.descends_mixture fun i => descends_candRule S T base e i,
      MovesMixture.chordMargin_mixture fun i => chordMargin_candRule S T base e i,
      fun _ => ⟨?_, ?_⟩, ?_, fun _ => rfl,
      fun r hr he => hmmin.trans (mass_bondSel S T base e r hr he hm₀)⟩
    · refine MovesMixture.pathMaps_mixture (fun i => ?_) fun _ => Finset.Subset.refl _
      exact pathMaps_flowRule _ _ _ _ (T := T₁) S.radii (htime _).1 (htime _).2.1
        (htime _).2.2 (mem_moving_of S.radii (idx_near i))
        fun t z ht q => (hjac _ _ t z ht q).2
    · exact MovesMixture.pathDescent_mixture fun i =>
        pathDescent_candRule S T base e i hCflow (zero_le_one.trans hb)
    · exact MovesMixture.spinMoves_mixture
        (fun i => spinMoves_candRule S T base e i hkf hrate) fun _ => Finset.Subset.refl _
  · exact (Nat.cast_le.mpr (moving_overlap hsub x)).trans hover

end SigmaModel.CompactTerminalSelectors
