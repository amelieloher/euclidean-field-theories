module

public import SigmaModel.Proofs.Moves.InitialSelectors.Family
public import SigmaModel.Statements.Moves.FlowTests

/-!
# CompactInitialSelectors (P2:L1583–1604, L1708–1769)

The selectors of the first stage, from the flow tests. A label chooses uniformly an ordered pair
of adjacent sites near its core, then a direction, and applies the projected flow with the weight
of `Weights.lean`. For `d.δ ≥ 1/2` the tests are used at the threshold `1/2`.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.MovesInitialSelectors

open SigmaModel.MovesMixture

variable {n R : ℕ} [NeZero R]

/-- The constants of the flows which do not depend on the volume. -/
structure FlowBounds (hn : 3 ≤ n) (δ h₀ t₀ : ℝ) (k : ℕ) (Cflow B : ℝ) : Prop where
  one : 9 / 2 ≤ B
  flow : Cflow ≤ B
  speed : 2 * t₀ ≤ B
  jets : ∀ (R : ℕ) [NeZero R] (y : Site R R) (t : ℝ) (z : Sph n), |t| ≤ 1 →
    smoothBound (fun r x => (stateMap (flowTri hn k t₀ y t z) r x : Amb n)) 10 B
  jac : ∀ (R : ℕ) [NeZero R] (y : Site R R) (t : ℝ) (z : Sph n), |t| ≤ 1 → ∀ q,
    B⁻¹ ≤ areaJac (stateMap (flowTri hn k t₀ y t z)) q ∧
      areaJac (stateMap (flowTri hn k t₀ y t z)) q ≤ B
  weights : ∀ (R : ℕ) [NeZero R] (y y' : Site R R) (z : Sph n) (b : ℝ), 1 ≤ b →
    smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
      weight δ h₀ k b y y' z fun x => r (.inl x)) 9 (B * b ^ B)

theorem exists_flowBounds (hn : 3 ≤ n) (δ h₀ : ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {k : ℕ}
    (hk : 2 ≤ k) {Cflow : ℝ} (hC : 0 ≤ Cflow) {E : ℝ} (hE : 0 ≤ E) :
    ∃ B : ℝ, E ≤ B ∧ FlowBounds hn δ h₀ t₀ k Cflow B := by
  obtain ⟨D, hD, hj⟩ := exists_flow_jets (n := n) hn ht₀ 10
  obtain ⟨A, hA1, hA⟩ := exists_flow_jac hn ht₀ hk
  obtain ⟨W, hW, hw⟩ := exists_smoothBound_weight (n := n) (δ := δ) (h₀ := h₀) k 9
  let B : ℝ := 5 + W + D + A + Cflow + 2 * t₀ + E
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have h92 : (9 : ℝ) / 2 ≤ B := by
    simp only [B]
    linarith
  have hWB : W ≤ B := by
    simp only [B]
    linarith
  have hAB : A ≤ B := by
    simp only [B]
    linarith
  have hDB : D ≤ B := by
    simp only [B]
    linarith
  refine ⟨B, by simp only [B]; linarith, h92, by simp only [B]; linarith,
    by simp only [B]; linarith, fun R _ y t z ht => ?_, fun R _ y t z ht q => ?_,
    fun R _ y y' z b hb => ?_⟩
  · exact smoothBound_of_le (hj R k y t z ht) hDB
  · obtain ⟨h1, h2⟩ := hA R y t z ht q
    exact ⟨(inv_anti₀ (lt_of_lt_of_le one_pos hA1) hAB).trans h1, h2.trans hAB⟩
  · refine smoothBound_of_le (hw R y y' z b hb) ?_
    have hs : Real.sqrt b ^ 9 = b ^ ((9 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hb)]
      norm_num
    rw [hs]
    exact mul_le_mul hWB (Real.rpow_le_rpow_of_exponent_le hb h92)
      (Real.rpow_nonneg (zero_le_one.trans hb) _) (hW.trans hWB)

variable {hn : 3 ≤ n} {δ h₀ t₀ b Cflow B : ℝ} {k k₀ : ℕ}

theorem isSelector_initialCandidate (j : InitialLabel R) (p : cands (core j) (k₀ + 1)) :
    (initialCandidate hn δ h₀ t₀ b k k₀ j p).IsSelector :=
  isSelector_candidate hn

theorem isSelector_initialRule (hR : 3 ≤ R) (j : InitialLabel R) :
    (initialRule hn δ h₀ t₀ b k k₀ j).IsSelector := by
  have : Nonempty (cands (core j) (k₀ + 1)) :=
    (cands_nonempty hR j (Nat.le_add_left 1 k₀)).to_subtype
  exact isSelector_mixture fun p => isSelector_initialCandidate j p

/-- Selector, locality, symmetry of the spins and the bounds. -/
theorem regular_initialRule (hk : 2 ≤ k) (hb : 1 ≤ b)
    (hB : FlowBounds hn δ h₀ t₀ k Cflow B) (ht₀ : 0 ≤ t₀) (hR : 3 ≤ R) (j : InitialLabel R) :
    let s := initialRule hn δ h₀ t₀ b k k₀ j
    s.IsSelector ∧ s.Local ∧ s.BlockMaps ∧ s.RotationEquivariant ∧ s.SmoothMaps B ∧
      s.WeightBounds b B ∧ s.PathMaps B := by
  intro s
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB.one
  have hg := fun p : cands (core j) (k₀ + 1) => cands_geometry (k := k) p.2
  have hmp : thick (core j) (k₀ + 1 + k) ⊆ thick (core j) (k₀ + 1 + k + 1) :=
    thick_mono _ (Nat.le_succ _)
  refine ⟨isSelector_initialRule hR j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact local_mixture hmp
      (fun p => local_candidate hn hk hmp (hg p).1 (hg p).2.1 (hg p).2.2)
      (fun _ => Finset.Subset.refl _) fun _ => Finset.Subset.refl _
  · exact blockMaps_mixture fun _ => blockMaps_candidate hn
  · exact rotationEquivariant_mixture (fun _ => inferInstanceAs (BorelSpace (Sph n)))
      fun _ => rotationEquivariant_candidate hn
  · refine smoothMaps_mixture fun p => smoothMaps_candidate hn (hB.jets R p.1.1)
      (hB.jac R p.1.1) fun m => ?_
    obtain ⟨D, -, h⟩ := exists_flow_jets (n := n) hn ht₀ m
    exact ⟨D, fun t z ht => h R k p.1.1 t z ht⟩
  · refine weightBounds_mixture hb hB1 fun p => weightBounds_candidate hn hB1 hb
      (fun z => hB.weights R p.1.1 p.1.2 z b hb) fun m => ?_
    obtain ⟨W, -, h⟩ := exists_smoothBound_weight (n := n) (δ := δ) (h₀ := h₀) k m
    exact ⟨_, fun z => h R p.1.1 p.1.2 z b hb⟩
  · exact pathMaps_mixture (fun p => pathMaps_candidate hn hk ht₀ hB.speed (hg p).1
      fun t z ht q => (hB.jac R p.1.1 t z ht q).2) fun _ => Finset.Subset.refl _

/-- Descent along the flows. -/
theorem descent_initialRule (hk : 2 ≤ k) (hh : 0 < h₀) (hb : 0 < b) (hCB : Cflow ≤ B)
    (hR : 3 ≤ R) (hf : ∀ y : Site R R, FlowDescent y k b t₀ h₀ Cflow n) (j : InitialLabel R) :
    let s := initialRule hn δ h₀ t₀ b k k₀ j
    s.Descends (fun r => torusEnergy 1 r.1) Set.univ (h₀ * t₀ ^ 2 / 4) ∧
      s.PathDescent (fun r => torusEnergy 1 r.1) Set.univ b B (h₀ * t₀ ^ 2 / 2) ∧
      (∀ mark, s.kind mark = .flow) ∧
      ∀ r mark, (r, mark) ∈ s.support → ∃ y ∈ s.moving,
        ∀ z ∉ ball y k, (s.map mark r).1 z = r.1 z := by
  intro s
  refine ⟨descends_mixture fun p => descends_candidate hn hR hk hh hb (hf p.1.1),
    pathDescent_mixture fun p => pathDescent_candidate hn hR hk hh hb hCB (hf p.1.1),
    fun _ => rfl, fun r mark _ => ?_⟩
  obtain ⟨p, z⟩ := mark
  exact moved_candidate (δ := δ) (h₀ := h₀) (b := b) (y' := p.1.2) (centre := labelCentre j)
    (patch := thick (core j) (k₀ + 1 + k + 1)) hn hk (cands_geometry (k := k) p.2).1 r z

/-- A selecting chord near the centre gives mass, P2:L1736–1754. -/
theorem mass_initialRule (hk : 2 ≤ k) (hδ : 0 < δ) (hh : 0 < h₀) (hR : 3 ≤ R) {m₀ : ℝ}
    (hm₀ : 0 ≤ m₀) (j : InitialLabel R) (r : Config (Site R R) n × Config Empty n) (e : Bond R)
    (he : e.1 ∈ ball (labelCentre j) k₀) (hc : 2 * δ ≤ chord r.1 e)
    (hgood : let good : Set (Sph n) := {z |
      flowFirst (logMoveCutoff e.1 k) (torusEnergy 1) r.1 z ≤ 0 ∧
        flowSecond (logMoveCutoff e.1 k) (torusEnergy 1) r.1 z ≤ -4 * h₀}
      MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good) :
    (((2 * (2 * (k₀ + 1) + 1) ^ 2) ^ 2 : ℕ) : ℝ)⁻¹ * m₀ ≤
      (initialRule hn δ h₀ t₀ b k k₀ j).mass r := by
  have h1 : siteMaxDist e.1 (labelCentre j) ≤ k₀ := by
    rw [siteMaxDist_comm']
    exact (CompactPass.mem_ball_iff _ _ _).mp he
  have hadj : siteDist e.1 e.tip = 1 := siteDist_step hR e.1 e.2
  have h2 : siteMaxDist e.tip e.1 ≤ 1 := by
    rw [siteMaxDist_comm']
    exact (siteMaxDist_le_siteDist _ _).trans hadj.le
  have h3 := siteMaxDist_triangle e.tip e.1 (labelCentre j)
  have hp : (e.1, e.tip) ∈ cands (core j) (k₀ + 1) :=
    mem_cands.mpr ⟨mem_thick.mpr ⟨labelCentre j, labelCentre_mem j,
        show siteMaxDist e.1 (labelCentre j) ≤ k₀ + 1 by omega⟩,
      mem_thick.mpr ⟨labelCentre j, labelCentre_mem j,
        show siteMaxDist e.tip (labelCentre j) ≤ k₀ + 1 by omega⟩, hadj⟩
  have hmass : m₀ ≤ (initialCandidate hn δ h₀ t₀ b k k₀ j ⟨_, hp⟩).mass r :=
    mass_candidate hn hδ hh r hR hk hc hgood
  have h := le_mixture_mass (centre := labelCentre j)
    (moving := thick (core j) (k₀ + 1 + k)) (patch := thick (core j) (k₀ + 1 + k + 1))
    (fun p => isSelector_initialCandidate (hn := hn) (δ := δ) (h₀ := h₀) (t₀ := t₀) (b := b)
      (k := k) j p) (C := 1) (fun _ _ _ => weight_le_one _ _ _ _ _ _ _ _) r ⟨_, hp⟩ hmass
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hm₀) h
  have hpos : 0 < Fintype.card (cands (core j) (k₀ + 1)) :=
    Fintype.card_pos_iff.mpr ⟨⟨_, hp⟩⟩
  refine inv_anti₀ (by exact_mod_cast hpos) ?_
  rw [Fintype.card_coe]
  exact_mod_cast card_cands j (k₀ + 1)

/-- Every site is moved by boundedly many labels. -/
theorem overlap_initialRule (x : Site R R) {K : ℕ} (hK : k₀ + 1 + k + 1 ≤ K) (hR : 3 ≤ R) :
    ((Finset.univ.filter fun j : InitialLabel R =>
      x ∈ (initialRule hn δ h₀ t₀ b k k₀ j :
        MoveRule (Site R R) Empty (Site R R) id noObs n).moving).card : ℝ) ≤
      3 * (2 * (K : ℝ) + 1) ^ 2 := by
  let S : Finset (InitialLabel R) :=
    (ball x K ×ˢ (Finset.univ : Finset (Fin 2))).image Sum.inl ∪ (ball x K).image Sum.inr
  have hsub : (Finset.univ.filter fun j : InitialLabel R =>
      x ∈ (initialRule hn δ h₀ t₀ b k k₀ j :
        MoveRule (Site R R) Empty (Site R R) id noObs n).moving) ⊆ S := by
    intro j hj
    have hx : x ∈ thick (core j) (k₀ + 1 + k) := (Finset.mem_filter.mp hj).2
    have h1 := thick_subset_ball (K := k₀ + 1 + k) (fun a ha => core_near hR j ha) hx
    have h2 := (CompactPass.mem_ball_iff _ _ _).mp h1
    have hc : labelCentre j ∈ ball x K := by
      rw [CompactPass.mem_ball_iff, siteMaxDist_comm']
      exact h2.trans hK
    cases j with
    | inl e =>
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩))
    | inr y => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)
  have hcard : S.card ≤ 3 * (2 * K + 1) ^ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := card_ball_le x K
    have h2 : ((ball x K ×ˢ (Finset.univ : Finset (Fin 2))).image
        (Sum.inl : Bond R → InitialLabel R)).card ≤ (ball x K).card * 2 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h3 : ((ball x K).image (Sum.inr : Site R R → InitialLabel R)).card ≤
        (ball x K).card := Finset.card_image_le
    omega
  exact_mod_cast (Finset.card_le_card hsub).trans hcard

theorem centre_initial (d : Tests) (b : ℝ) (j : InitialLabel R) :
    (initialPassData d b : PassData (Site R R) Empty (Site R R) (InitialLabel R) n).centre j =
      labelCentre j := by
  cases j <;> rfl

/-- All clauses of `InitialSelectors` for one volume. -/
theorem initialSelectors_initialRule (d : Tests) {δ m₀ : ℝ} (hδ : 0 < δ) (hδd : δ ≤ d.δ)
    (hk : 2 ≤ k) (hh : 0 < h₀) (ht₀ : 0 ≤ t₀) (hb : 1 ≤ b) (hm₀ : 0 ≤ m₀)
    (hB : FlowBounds hn δ h₀ t₀ k Cflow B)
    (hBK : 3 * (2 * ((d.rcut + 1 + k + 2 : ℕ) : ℝ) + 1) ^ 2 ≤ B) (hR : 3 ≤ R)
    (hf : ∀ y : Site R R, FlowDescent y k b t₀ h₀ Cflow n)
    (hgood : ∀ (e : Bond R) (q : Config (Site R R) n), δ ≤ chord q e →
      let good : Set (Sph n) := {z |
        flowFirst (logMoveCutoff e.1 k) (torusEnergy 1) q z ≤ 0 ∧
          flowSecond (logMoveCutoff e.1 k) (torusEnergy 1) q z ≤ -4 * h₀}
      MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good) :
    InitialSelectors d b B (h₀ * t₀ ^ 2 / 4) (h₀ * t₀ ^ 2 / 2)
      ((((2 * (2 * (d.rcut + 1 + 1) + 1) ^ 2) ^ 2 : ℕ) : ℝ)⁻¹ * m₀)
      (d.rcut + 1 + k + 2) (d.rcut + 1) k (d.rcut + 1 + k + 2 + 1)
      (initialRule (R := R) hn δ h₀ t₀ b k (d.rcut + 1)) := by
  unfold InitialSelectors
  intro q
  have hq : ∀ j, q.centre j = labelCentre j := centre_initial d b
  refine ⟨fun j => ?_, fun j => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
      regular_initialRule (k₀ := d.rcut + 1) hk hb hB ht₀ hR j
    refine ⟨h1, h2, h3, h4, h5, h6, (hq j).symm,
      ⟨_, subset_thick _ _ (labelCentre_mem j)⟩, ?_, ?_, ?_, ?_⟩
    · rw [hq]
      exact (thick_subset_ball fun a ha => core_near hR j ha).trans
        (le_of_eq (congrArg (ball _) (by omega)))
    · rw [hq]
      exact (thick_subset_ball fun a ha => core_near hR j ha).trans
        (le_of_eq (congrArg (ball _) (by omega)))
    · change initialPatch d j ⊆ thick (core j) (d.rcut + 1 + 1 + k + 1)
      cases j with
      | inl e => exact subset_thick _ _
      | inr y => exact ball_subset_thick (Finset.mem_singleton_self _) (by omega)
    · rw [hq]
      exact ball_subset_thick (labelCentre_mem j) (by omega)
  · obtain ⟨h1, h2, h3, h4⟩ :=
      descent_initialRule (k₀ := d.rcut + 1) (δ := δ) (hn := hn) hk hh
        (lt_of_lt_of_le one_pos hb) hB.flow hR hf j
    refine ⟨h1, (regular_initialRule hk hb hB ht₀ hR j).2.2.2.2.2.2, h2, h3, h4, fun r he => ?_⟩
    obtain ⟨e, he, hc⟩ := he
    rw [hq] at he
    have h2δ : 2 * δ ≤ chord r.1 e := le_trans (by linarith) hc
    exact mass_initialRule hk hδ hh hR hm₀ j r e he h2δ (hgood e r.1 (by linarith))
  · exact (overlap_initialRule x (by omega) hR).trans hBK

end SigmaModel.MovesInitialSelectors

namespace SigmaModel

open Compact MovesInitialSelectors

/-- The selectors of the first stage, from the flow tests. -/
theorem CompactInitialSelectors.proof_of (h : CompactInitialFlowTests.Stmt) :
    CompactInitialSelectors.Stmt := by
  intro n hn d hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hδd, -⟩ := hd
  have hδ : 0 < min d.δ (1 / 2) := lt_min hδd (by norm_num)
  obtain ⟨k, t₀, h₀, Cflow, m₀, b₀, hk, ht₀, hh, hC, hm₀, hb₀, hf⟩ :=
    h n hn (min d.δ (1 / 2)) hδ ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨B, hBK, hB⟩ := exists_flowBounds hn (min d.δ (1 / 2)) h₀ ht₀.le hk hC.le
    (E := 3 * (2 * ((d.rcut + 1 + k + 2 : ℕ) : ℝ) + 1) ^ 2) (by positivity)
  refine ⟨B, h₀ * t₀ ^ 2 / 4, h₀ * t₀ ^ 2 / 2,
    (((2 * (2 * (d.rcut + 1 + 1) + 1) ^ 2) ^ 2 : ℕ) : ℝ)⁻¹ * m₀, b₀,
    d.rcut + 1 + k + 2, k, d.rcut + 1 + k + 2 + 1, le_trans (by norm_num) hB.one, by positivity,
    by positivity, mul_pos (inv_pos.mpr (by exact_mod_cast (by positivity :
      0 < (2 * (2 * (d.rcut + 1 + 1) + 1) ^ 2) ^ 2))) hm₀, hb₀, by omega, by omega,
    fun b hb => ?_⟩
  have hb1 : 1 ≤ b := hb₀.trans hb
  refine ⟨fun R _ j => initialRule hn (min d.δ (1 / 2)) h₀ t₀ b k (d.rcut + 1) j,
    fun R _ hR => ?_, fun R R' _ _ hR hR' same => ?_⟩
  · have hR3 : 3 ≤ R := by omega
    have hRk : 100 * (k + 1) ≤ R := by omega
    have hflow : ∀ y : Site R R, FlowDescent y k b t₀ h₀ Cflow n := fun y q z h1 h2 Q hQ =>
      (hf R hRk (y, 0) q y (Or.inl rfl)).2 b hb z h1 h2 Q hQ
    refine ⟨initialSelectors_initialRule d hδ (min_le_left _ _) hk hh ht₀.le hb1 hm₀.le hB hBK
      hR3 hflow fun e q hc => (hf R hRk e q e.1 (Or.inl rfl)).1 hc, fun σ hσ j j' hp _ => ?_⟩
    have hcore := core_symmetry d hσ (by omega) hR3 (j := j) (j' := j') hp
    obtain ⟨h1, h2, e, he, hkind, ha⟩ := symmetric_initial hn (min d.δ (1 / 2)) h₀ t₀ b k
      (d.rcut + 1) hσ hcore
    exact ⟨h1, h2, e, he, hkind, fun r => ⟨rfl, fun mark => ha r mark⟩⟩
  · intro j j' s hs _ m _ P _
    exact rulesAgree_initial P hn (min d.δ (1 / 2)) h₀ t₀ b hk j j' (core_subset_patch d j)
      (core_subset_patch d j') (core_match d m (by omega) (by omega) (by omega)) (by omega)
      (by omega)

end SigmaModel
