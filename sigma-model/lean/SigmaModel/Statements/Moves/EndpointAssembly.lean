module

public import SigmaModel.Statements.Moves.ObservationAssembly
public import SigmaModel.Statements.Moves.EndpointSelectors

/-! p.cpt.moves, p.cpt.descent, l.cpt.count (P2:L1509–1536, L1651–1769).
Terminal and replacement assemblies. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.Compact

theorem isOpen_ambientChart_univ {X : Type*} [Fintype X] {n : ℕ} :
    IsOpen (ambientChart (Set.univ : Set (Config X n))) := by
  have : ambientChart (Set.univ : Set (Config X n)) = ⋂ x, {v | v x ≠ 0} := by
    ext v
    simp [ambientChart]
  rw [this]
  exact isOpen_iInter_of_finite fun x => isOpen_ne_fun (continuous_apply x) continuous_const

open scoped ContDiff in
/-- Smoothness at fixed volume bounds every order, by compactness of the sphere product. -/
theorem smoothBound_all {X : Type*} [Fintype X] {n : ℕ} {F : Config X n → ℝ}
    (h : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart Set.univ)) (m : ℕ) :
    ∃ D : ℝ, smoothBound F m D := by
  have hmem : ∀ q : Config X n, (fun x => (q x : Amb n)) ∈
      ambientChart (Set.univ : Set (Config X n)) :=
    fun q => ⟨fun x => by
      have := norm_eq_of_mem_sphere (q x)
      intro h0
      have h0 : (q x : Amb n) = 0 := h0
      rw [h0] at this
      simp at this, trivial⟩
  have hb : ∀ k : ℕ, ∃ D : ℝ, ∀ q : Config X n,
      ‖iteratedFDeriv ℝ k (normalizedExtension F) (fun x => (q x : Amb n))‖ ≤ D := by
    intro k
    have hc : ContinuousOn (iteratedFDeriv ℝ k (normalizedExtension F))
        (ambientChart (Set.univ : Set (Config X n))) := by
      have := h.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        isOpen_ambientChart_univ.uniqueDiffOn
      exact this.congr fun v hv =>
        (iteratedFDerivWithin_of_isOpen k isOpen_ambientChart_univ hv).symm
    have hc' : Continuous fun q : Config X n =>
        ‖iteratedFDeriv ℝ k (normalizedExtension F) (fun x => (q x : Amb n))‖ := by
      refine (hc.comp_continuous (by fun_prop) hmem).norm
    obtain ⟨D, hD⟩ := (isCompact_range hc').bddAbove
    exact ⟨D, fun q => hD ⟨q, rfl⟩⟩
  choose D hD using hb
  refine ⟨∑ k ∈ Finset.range (m + 1), |D k|, h, fun q k hk => ?_⟩
  exact (hD k q).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |D k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))))

theorem passRatio_const {X Y J : Type*} {R n : ℕ} [NeZero R] [Fintype X] [Fintype Y]
    {block : X → Site R R} {obs : Y → Site R R} {q : PassData X Y (Site R R) J n} {b C : ℝ} {k : ℕ}
    (h : LocalPassExtension block obs q b C k) (j : J) :
    PassRatioRegular (fun _ => q.pass j) b C :=
  ⟨fun _ _ => ⟨(h j).1, (h j).2.2.1⟩,
    fun m => (smoothBound_all (h j).2.2.1.1 m).imp fun _ hD _ _ => hD,
    fun _ _ => continuousOn_const⟩

theorem ball_mono {R : ℕ} (y : Site R R) {D D' : ℕ} (hD : D' ≤ D) : ball y D' ⊆ ball y D := by
  intro x hx
  simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx ⊢
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hx
  refine ⟨(u + (D - D'), v + (D - D')), ⟨by dsimp at hu ⊢; omega, by dsimp at hv ⊢; omega⟩, ?_⟩
  ext <;> · push_cast [Nat.cast_sub hD]; simp; ring

/-- The normalised family of one stage without trial ratio. -/
theorem family_normalised {X Y J : Type} {R n : ℕ} [NeZero R] [Fintype X] [Fintype Y] [Fintype J]
    {block : X → Site R R} {obs : Y → Site R R} {q : PassData X Y (Site R R) J n}
    {running : Set (Config X n × Config Y n)} {b Bsel B B' Cpass mmin : ℝ} {k k₀ D Dsel : ℕ}
    {M : ℝ → ℝ} (hmmin : 0 < mmin) (hb : 1 ≤ b) (hBsel : 1 ≤ Bsel) (hBB : Bsel ≤ B)
    (hB' : 1 ≤ B') (hB'B : B' ≤ B) (hD : Dsel ≤ D) (hM : ∀ t, mmin ≤ t → M t = t)
    (hnorm : ∀ (X Y B : Type) [Fintype X] [Fintype Y] [DecidableEq B] (block : X → B) (obs : Y → B)
      (n : ℕ) (j : MoveRule X Y B block obs n) (P : ℝ → j.State → ℝ) (b : ℝ), 1 ≤ b →
      j.IsSelector → j.WeightBounds b (max Bsel Cpass) → PassRatioRegular P b (max Bsel Cpass) →
      (j.normalised M P).ContinuousJets ∧
      ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2,
        ((j.normalised M P).ruleAt θ).Normalized ∧
        ((j.normalised M P).ruleAt θ).WeightBounds b B')
    (hpass : LocalPassExtension block obs q b Cpass k₀) (hCpass : 1 ≤ Cpass)
    {sel : J → MoveRule X Y (Site R R) block obs n}
    (hs : ∀ j, (sel j).IsSelector ∧ (sel j).Local ∧ (sel j).BlockMaps ∧
      (sel j).RotationEquivariant ∧
      (sel j).SmoothMaps Bsel ∧ (sel j).WeightBounds b Bsel ∧
      (sel j).centre = q.centre j ∧ (sel j).moving.Nonempty ∧
      (sel j).moving ⊆ ball (q.centre j) k ∧ (sel j).patch ⊆ ball (q.centre j) Dsel ∧
      q.patch j ⊆ (sel j).patch ∧ ball (q.centre j) k₀ ⊆ (sel j).patch ∧
      ∀ Q ∈ q.cutoffs, (Q ∩ (sel j).moving).Nonempty → Q ⊆ (sel j).patch)
    (hact : ∀ r ∈ running, ∀ j, q.pass j r < 1 → mmin ≤ (sel j).mass r)
    (hover : ∀ x, ((Finset.univ.filter fun j => x ∈ (sel j).moving).card : ℝ) ≤ Bsel) :
    RuleFamily q running b B k D
      (fun j => ((sel j).normalised M fun _ => q.pass j).ruleAt 1) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := by norm_num
  have hN := fun j => (hnorm _ _ _ _ _ n (sel j) (fun _ => q.pass j) b hb (hs j).1
    ((hs j).2.2.2.2.2.1.mono hb (by linarith) (le_max_left _ _))
    ((passRatio_const hpass j).mono hb (by linarith) (le_max_right _ _))).2 1 h1
  refine ⟨fun j => (hs j).1.2.2.2.1, fun j => ?_, fun x => (hover x).trans hBB⟩
  obtain ⟨s1, s2, s3, s4, s5, _, s7, s8, s9, s10, s11, s12, s13⟩ := hs j
  refine ⟨(hN j).1, ?_, s3, ?_, s5.mono (by linarith) hBB, (hN j).2.mono hb (by linarith) hB'B, s7,
    s8, s9, s10.trans (ball_mono _ hD), s11, s13, ?_⟩
  · exact local_normalised 1 s2 fun r r' hx hy => (hpass j).2.2.2 r r'
      (fun x hx' => hx x (s12 hx')) (fun y hy' => hy y (s12 hy'))
  · exact equivariant_normalised 1 s1 s4 (hpass j).2.1
  · intro r hr
    refine pass_normalised 1 hmmin hM r ?_
    by_cases hp : q.pass j r = 1
    · exact Or.inl hp
    · exact Or.inr (hact r hr j (lt_of_le_of_ne ((hpass j).1 r).2 hp))

theorem endpointMatches_normalised {R R' n : ℕ} [NeZero R] [NeZero R'] {J J' : Type*}
    {q : PassData (Site R R) Empty (Site R R) J n}
    {q' : PassData (Site R' R') Empty (Site R' R') J' n}
    {D Dsel : ℕ} (hD : Dsel ≤ D) {paths same : Bool} {M : ℝ → ℝ}
    {sel : J → MoveRule (Site R R) Empty (Site R R) id noObs n}
    {sel' : J' → MoveRule (Site R' R') Empty (Site R' R') id noObs n}
    (hs : ∀ j, (sel j).IsSelector) (hs' : ∀ j, (sel' j).IsSelector)
    (h : EndpointMatches q.stencil q'.stencil Dsel paths same sel sel') :
    EndpointMatches q q' D paths same
      (fun j => ((sel j).normalised M fun _ => q.pass j).ruleAt 1)
      (fun j => ((sel' j).normalised M fun _ => q'.pass j).ruleAt 1) := by
  intro j j' s hsD hne m hm Q hpass
  exact rulesAgree_normalised Q (hs j) (hs' j') 1
    (h j j' s (by omega) hne m hm Q fun _ _ _ => rfl) hpass

theorem endpointSymmetric_normalised {R n : ℕ} [NeZero R] {J : Type*}
    {q : PassData (Site R R) Empty (Site R R) J n} {paths : Bool} {M : ℝ → ℝ}
    {sel : J → MoveRule (Site R R) Empty (Site R R) id noObs n} (hs : ∀ j, (sel j).IsSelector)
    (h : EndpointSymmetric q.stencil paths sel) :
    EndpointSymmetric q paths (fun j => ((sel j).normalised M fun _ => q.pass j).ruleAt 1) := by
  intro σ hσ j j' hpatch hpass
  let act := fun r : Config (Site R R) n × Config Empty n =>
    (r.1 ∘ σ.symm, r.2 ∘ (Equiv.refl Empty).symm)
  obtain ⟨h1, h2, e, h3, h4, h5⟩ := h σ hσ j j' hpatch (fun _ => rfl)
  have := (hs j).2.2.1
  have := (hs j').2.2.1
  refine ⟨h1, h2, e, h3, h4, fun r => ?_⟩
  obtain ⟨-, k⟩ := h5 r
  have hm : (sel j).mass r = (sel j').mass (act r) :=
    mass_transport e h3 r (act r) fun mark => (k mark).1.symm
  refine ⟨?_, fun mark => ⟨?_, (k mark).2⟩⟩
  · change 1 - (1 - q.pass j' (act r)) * (sel j').mass (act r) / M ((sel j').mass (act r)) =
      1 - (1 - q.pass j r) * (sel j).mass r / M ((sel j).mass r)
    rw [← hm, hpass r]
  · change (1 - q.pass j' (act r)) * (sel j').fail (act r, e mark) / M ((sel j').mass (act r)) =
      (1 - q.pass j r) * (sel j).fail (r, mark) / M ((sel j).mass r)
    rw [← hm, hpass r]
    congr 2
    exact (k mark).1

end SigmaModel.Compact

namespace SigmaModel

/-- P2:L1522–1536 for n=3 at an observation. -/
theorem observationReplacementMoves
    (hnorm : CompactSelectorNormalization.Stmt) (hjets : CompactPassRatioJets.Stmt)
    (hcount : CompactSupportedCounts.Stmt) (hmeans : CompactRunningMeans.Stmt)
    (hsel : CompactReplacementSelectors.Stmt) : CompactObservationReplacementMoves.Stmt := by
  intro φ hφ cstar Cstar csp hcs hCs hsp
  obtain ⟨ε, hε, hsel⟩ := hsel φ hφ cstar Cstar csp hcs hCs hsp
  refine ⟨ε, hε, ?_⟩
  intro L hL C c agr hC hc hagr π
  obtain ⟨τc, hτc, hτc1, hcount⟩ := hcount 3 le_rfl φ hφ L hL
  obtain ⟨ζ₀, τs, hz, hz1, hts, hts1, hsel⟩ := hsel L hL C c agr hC hc hagr π
  obtain ⟨Cm, hCm, hmeans⟩ := hmeans φ hφ
  refine ⟨ζ₀, min τc τs, hz, hz1, lt_min hτc hts, (min_le_left _ _).trans_lt hτc1, ?_⟩
  intro ζ τ a1 a2 a3 a4 ν a5 a6
  obtain ⟨T₀, hT, hsel⟩ := hsel ζ τ a1 a2 a3 (a4.trans (min_le_right _ _)) ν a5 a6
  obtain ⟨T₁, hT₁, hsmall₁⟩ := small_T (τ := τ / 32) (K := 1) (by positivity) one_pos
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨T₂, hT₂, hsmall₂⟩ := small_T (τ := τ / 8) (K := Cm * L) (by positivity) (by positivity)
  refine ⟨min T₀ (min T₁ T₂), lt_min hT (lt_min hT₁ hT₂), ?_⟩
  intro T a7 a8
  have hTa := a8.trans (min_le_left _ _)
  have hTb := (a8.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hTc := (a8.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨w₀, hw, hw1, hsel⟩ := hsel T a7 hTa
  refine ⟨w₀, hw, hw1, ?_⟩
  intro w a9 a10 A₀ D₀ hA₀
  obtain ⟨δ₀, hδ, hsel⟩ := hsel w a9 a10 A₀ D₀ hA₀
  refine ⟨δ₀, hδ, ?_⟩
  intro d hd e1 e2 e3 e4 e5 e6 e7 cτ cm s₀ k₀ Cpass hs₀ hCpass
  subst e3 e4 e6
  obtain ⟨c₀, cnoise, kf, p1, p3, hsel⟩ := hsel d hd e1 e2 rfl rfl e5 rfl e7 cτ cm s₀ k₀ hs₀
  obtain ⟨Dsw, hcount⟩ := hcount C c agr hC hc hagr d hd (a4.trans (min_le_left _ _))
    (by simpa using hsmall₁ d.T a7 hTb) s₀ kf c₀ cnoise p1 p3
  obtain ⟨Bsel, mmin, b₀, k, D, q1, q2, q3, q4, hD1, hsel⟩ := hsel Dsw
  obtain ⟨N, A, hcount⟩ := hcount k ⌊Bsel⌋₊
  obtain ⟨M, B', hB', _, hM1, hM, hnorm⟩ :=
    hnorm mmin (max Bsel Cpass) q2 (q1.trans (le_max_left _ _))
  let B := max (max Bsel B') (max (A : ℝ) 2)
  have hBB : Bsel ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB'B : B' ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hAB : (A : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2B : (2 : ℝ) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, c₀, cnoise, b₀, k, D, N, by linarith, p1, p3, q3, q4, hD1, ?_⟩
  intro b hb ref hvref hrem hsym
  have hb1 : 1 ≤ b := q3.trans hb
  have hhalf : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hmean : ∀ g : Grid, g.Legal → g.L = L → ∀ (q : Config g.X 3) (V : Config g.Y 3),
      Ecut d.rate q ≤ 6 * d.T → (∀ Y, 3 / 4 < ‖g.mean φ q Y‖) ∧
        ((∀ Y, g.noiseChord φ q V Y ≤ 2 * d.ν₀) → V ∈ chart (d.τ / 4)) := by
    intro g hg hgL
    refine hmeans d hd g hg (by omega) ?_ 3 le_rfl
    have := hsmall₂ d.T a7 hTc
    rw [hgL]
    linarith
  obtain ⟨selRef, s1, s2, s3, hsel⟩ := hsel b hb Cpass ref (hvref 1 hhalf (by norm_num)) hrem hsym
  have hgood := ratios_good le_rfl hjets hd q2 hb1 q1 hCpass hBB hB'B hB' le_rfl hD1
    (square_le hAB h2B hD1) hM hnorm hcount (hmean ref.g (hvref 1 hhalf (by norm_num)).1
      (hvref 1 hhalf (by norm_num)).2.1) hvref s1
  refine ⟨selRef, _, ⟨hgood.1, fun θ h0 h1 => ⟨hgood.2 θ h0 h1,
    matches_normalised le_rfl (fun j => (s1.1 j).1) (fun j => (s1.1 j).1) s2 θ,
    symmetric_normalised (fun j => (s1.1 j).1) s3 θ⟩⟩, ?_⟩
  intro a Kbar hva hK1 hK2 hK3 hle hinc
  obtain ⟨sel, u1, u2, u3⟩ := hsel a Kbar (hva 1 hhalf (by norm_num)) hK1 hK2 hK3 hle hinc
  have hgood := ratios_good le_rfl hjets hd q2 hb1 q1 hCpass hBB hB'B hB' le_rfl hD1
    (square_le hAB h2B hD1) hM hnorm hcount (hmean a.g (hva 1 hhalf (by norm_num)).1
      (hva 1 hhalf (by norm_num)).2.1) hva u1
  exact ⟨sel, _, hgood.1, fun θ h0 h1 => ⟨hgood.2 θ h0 h1,
    matches_normalised le_rfl (fun j => (u1.1 j).1) (fun j => (u1.1 j).1) u2 θ,
    matches_normalised le_rfl (fun j => (u1.1 j).1) (fun j => (s1.1 j).1) u3 θ⟩⟩

/-! ### The last stage -/

/-- A final pass below one has a selecting chord, P2:L1463–1469. -/
theorem terminal_selecting {R n : ℕ} [NeZero R] {d : Tests} (hd : d.Valid) {cut : PassProfile 1 2}
    {a₂ : ℝ} (ha : 8 < a₂) (hδ : 2 * d.δ < 8 / (d.mesh : ℝ)) (q : Config (Site R R) n) (e : Bond R)
    (h : terminalPass d.mesh 8 a₂ cut q e < 1) : 2 * d.δ ≤ chord q e := by
  have hmesh : (0 : ℝ) < d.mesh := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := hd
    exact_mod_cast hm
  by_contra hlt
  push Not at hlt
  have hc : chord q e < 8 / d.mesh := hlt.trans hδ
  have h8 : d.mesh * chord q e < 8 := by
    rw [lt_div_iff₀ hmesh] at hc
    linarith
  have hc0 : 0 ≤ d.mesh * chord q e := mul_nonneg hmesh.le (norm_nonneg _)
  refine h.ne (cut.one _ ?_)
  split_ifs <;> first
    | (rw [div_le_one (by norm_num)]; exact h8.le)
    | (rw [div_le_one (by linarith)]; linarith)

theorem terminal_good {R n : ℕ} [NeZero R] (hR : 3 ≤ R) {d : Tests} (hd : d.Valid)
    {U : Config (Site R R) n → ℝ} {cut : PassProfile 1 2} {a₂ : ℝ} (ha : 8 < a₂)
    (hδ : 2 * d.δ < 8 / (d.mesh : ℝ))
    {C c agr b Bsel B B' Cpass c₀ cpath mmin : ℝ} {k kf s₀ D Dsel Dsw N A : ℕ} {paths : Bool}
    {M : ℝ → ℝ} (hmmin : 0 < mmin) (hb : 1 ≤ b) (hBsel : 1 ≤ Bsel) (hBB : Bsel ≤ B)
    (hB' : 1 ≤ B') (hB'B : B' ≤ B) (hD : Dsel ≤ D) (hD1 : 1 ≤ D)
    (hA : (A : ℝ) * (D : ℝ) ^ 2 ≤ B * (D : ℝ) ^ B) (hM : ∀ t, mmin ≤ t → M t = t)
    (hnorm : ∀ (X Y B : Type) [Fintype X] [Fintype Y] [DecidableEq B] (block : X → B) (obs : Y → B)
      (n : ℕ) (j : MoveRule X Y B block obs n) (P : ℝ → j.State → ℝ) (b : ℝ), 1 ≤ b →
      j.IsSelector → j.WeightBounds b (max Bsel Cpass) → PassRatioRegular P b (max Bsel Cpass) →
      (j.normalised M P).ContinuousJets ∧
      ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2,
        ((j.normalised M P).ruleAt θ).Normalized ∧
        ((j.normalised M P).ruleAt θ).WeightBounds b B')
    (hcount : ∀ (R : ℕ) [NeZero R], 3 ≤ R → MoveTruncation (R := R) (n := n) d →
      ∀ U : Config (Site R R) n → ℝ, IsRegularEnergy d.τ C c U →
        IncrementMatch true d.τ C agr s₀ U U →
      ∀ (rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n) (paths : Bool) (D : ℕ),
        1 ≤ D →
        (∀ j, (rules j).moving.Nonempty ∧ (rules j).moving ⊆ ball (rules j).centre k ∧
          (rules j).patch ⊆ ball (rules j).centre D ∧
          (rules j).SpinMoves d U kf Dsw c₀ paths ∧ ∀ mark, (rules j).kind mark ≠ .noise) →
        (∀ x, (Finset.univ.filter fun j => x ∈ (rules j).moving).card ≤ ⌊Bsel⌋₊) →
        RuleFamilyCounts rules {r | Ecut d.rate r.1 ≤ 3 * d.T} {r | r.1 ∈ endpointRunning d}
          paths N (A * D ^ 2))
    (hU : IsRegularEnergy d.τ C c U) (hUm : IncrementMatch true d.τ C agr s₀ U U)
    (htr : MoveTruncation (R := R) (n := n) d)
    (hpass : LocalPassExtension (n := n) (id : Site R R → Site R R) noObs
      (terminalPassData d a₂ cut) b Cpass 1) (hCpass : 1 ≤ Cpass)
    {sel : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n}
    (hsel : TerminalSelectors d U cut a₂ b Bsel c₀ cpath mmin k kf Dsel Dsw paths sel) :
    TerminalRuleGood d U cut a₂ b B c₀ cpath k D N paths
      (fun j => ((sel j).normalised M fun _ => (terminalPassData d a₂ cut).pass j).ruleAt 1) := by
  obtain ⟨hs1, hs2, hs3⟩ := hsel
  have hsub := fun j => support_normalised (M := M)
    (P := fun _ => (terminalPassData (n := n) d a₂ cut).pass j) 1 (hs1 j).1
  refine ⟨family_normalised hmmin hb hBsel hBB hB' hB'B hD hM hnorm hpass hCpass hs1
    (fun r hr j hj => (hs2 j).2.2.2.2.2 r hr (terminal_selecting hd ha hδ r.1 j hj)) hs3,
    fun j => ?_, ?_⟩
  · obtain ⟨t1, t2, t3, _, t5, _⟩ := hs2 j
    exact ⟨fun r mark hr => t1 r mark (hsub j hr), fun r mark hr => t2 r mark (hsub j hr),
      fun hp => ⟨(t3 hp).1.mono hBB, fun r mark hr => (t3 hp).2.mono hb hBB r mark (hsub j hr)⟩, t5⟩
  · have hc := hcount R hR htr U hU hUm
      (fun j => ((sel j).normalised M fun _ => (terminalPassData d a₂ cut).pass j).ruleAt 1)
      paths D hD1
      (fun j => ⟨(hs1 j).2.2.2.2.2.2.2.1,
        (hs1 j).2.2.2.2.2.2.1 ▸ (hs1 j).2.2.2.2.2.2.2.2.1,
        (hs1 j).2.2.2.2.2.2.1 ▸ (hs1 j).2.2.2.2.2.2.2.2.2.1.trans (ball_mono _ hD),
        fun r mark hr => (hs2 j).2.2.2.1 r mark (hsub j hr), fun mark => by
          have h := (hs2 j).2.2.2.2.1 mark
          change (sel j).kind mark ≠ .noise
          rw [h]
          cases paths <;> simp⟩)
      (fun x => Nat.le_floor (hs3 x))
    intro r hr word hw
    obtain ⟨c1, c2, c3, c4⟩ := hc r hr word hw
    refine ⟨c1, c2, fun hre j => (c3 hre j).trans ?_, c4⟩
    have : ((A * D ^ 2 : ℕ) : ℝ) ≤ ⌈B * (D : ℝ) ^ B⌉₊ := by
      push_cast
      exact hA.trans (Nat.le_ceil _)
    exact_mod_cast this

/-- P2:L1509–1536 at i=J for n≥4. -/
theorem terminalMatchedMoves
    (hnorm : CompactSelectorNormalization.Stmt) (hpass : CompactEndpointPasses.Stmt)
    (hcount : CompactTerminalCounts.Stmt) (hsel : CompactTerminalSelectors.Stmt) :
    CompactTerminalMatchedMoves.Stmt := by
  intro n hn C c cstar Cstar csp agr hC hc hcs hCs hsp hagr π cut a₂ ha
  obtain ⟨ζ₀, τ₀, hz, hz1, ht, ht1, hsel⟩ :=
    hsel n hn C c cstar Cstar csp agr hC hc hcs hCs hsp hagr π cut a₂ ha
  refine ⟨ζ₀, τ₀, hz, hz1, ht, ht1, ?_⟩
  intro ζ τ a1 a2 a3 a4
  obtain ⟨T₀, hT, hsel⟩ := hsel ζ τ a1 a2 a3 a4
  obtain ⟨T₁, hT₁, hsmall₁⟩ := small_T (τ := τ / 32) (K := 1) (by positivity) one_pos
  refine ⟨min T₀ T₁, lt_min hT hT₁, ?_⟩
  intro T a7 a8
  obtain ⟨w₀, hw, hw1, hsel⟩ := hsel T a7 (a8.trans (min_le_left _ _))
  refine ⟨w₀, hw, hw1, ?_⟩
  intro w a9 a10
  obtain ⟨δ₀, hδ, hsel⟩ := hsel w a9 a10
  refine ⟨δ₀, hδ, ?_⟩
  intro d hd e1 e2 e3 e4 e5 e6 hmesh s₀
  subst e3 e4
  obtain ⟨c₀, cpath, kf, p1, p2, hsel⟩ := hsel d hd e1 e2 rfl rfl e5 e6 s₀
  obtain ⟨Dsw, hcount⟩ := hcount n (by omega) C c agr hC hc hagr d hd
    (by simpa using hsmall₁ d.T a7 (a8.trans (min_le_right _ _))) s₀ kf c₀ p1
  obtain ⟨Bsel, mmin, b₀, k, q1, q2, q3, q4, hsel⟩ := hsel Dsw
  obtain ⟨N, A, hcount⟩ := hcount k ⌊Bsel⌋₊
  obtain ⟨Cpass, hCpass, hpass⟩ := hpass n (by omega) d hd cut a₂ ha
  obtain ⟨M, B', hB', _, hM1, hM, hnorm⟩ :=
    hnorm mmin (max Bsel Cpass) q2 (q1.trans (le_max_left _ _))
  let B := max (max Bsel B') (max (A : ℝ) 2)
  have hBB : Bsel ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB'B : B' ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hAB : (A : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2B : (2 : ℝ) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, c₀, cpath, b₀, k, N, by linarith, p1, p2, q3, q4, ?_⟩
  intro b hb D R' _ hR' hdiv U' K' g1 g2 g3 g4 g5 g6
  have hb1 : 1 ≤ b := q3.trans hb
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hD : ⌈Bsel * (1 + Real.log b)⌉₊ ≤ D := Nat.ceil_mono (by gcongr)
  have hD1 : 1 ≤ D := Nat.one_le_ceil_iff.mpr (by positivity)
  obtain ⟨sel', s1, s2, s3, hsel⟩ := hsel b hb R' (by omega) U' K' g1 g2 g3 g4 g5
  refine ⟨_, terminal_good (by omega) hd ha hmesh q2 hb1 q1 hBB hB' hB'B hD hD1
    (square_le hAB h2B hD1) hM hnorm hcount g1 g4 g6 (hpass R' (by omega) b hb1).2 hCpass s1,
    endpointMatches_normalised hD (fun j => (s1.1 j).1) (fun j => (s1.1 j).1) s2,
    endpointSymmetric_normalised (fun j => (s1.1 j).1) s3, ?_⟩
  intro R _ hR hm hRR U K u1 u2 u3 u4 u5 u6
  obtain ⟨sel, t1, t2, t3⟩ := hsel R (by omega) hRR U K u1 u2 u3 u4 u5
  exact ⟨_, terminal_good (by omega) hd ha hmesh q2 hb1 q1 hBB hB' hB'B hD hD1
    (square_le hAB h2B hD1) hM hnorm hcount u1 u4 u6 (hpass R (by omega) b hb1).2 hCpass t1,
    endpointMatches_normalised hD (fun j => (t1.1 j).1) (fun j => (t1.1 j).1) t2,
    endpointMatches_normalised hD (fun j => (t1.1 j).1) (fun j => (s1.1 j).1) t3⟩

/-- P2:L1522–1536 at i=J for n=3. -/
theorem terminalReplacementMoves
    (hnorm : CompactSelectorNormalization.Stmt) (hpass : CompactEndpointPasses.Stmt)
    (hcount : CompactTerminalCounts.Stmt) (hsel : CompactTerminalReplacementSelectors.Stmt) :
    CompactTerminalReplacementMoves.Stmt := by
  intro cstar Cstar csp hcs hCs hsp
  obtain ⟨ε, hε, hsel⟩ := hsel cstar Cstar csp hcs hCs hsp
  refine ⟨ε, hε, ?_⟩
  intro C c agr hC hc hagr π cut a₂ ha
  obtain ⟨ζ₀, τ₀, hz, hz1, ht, ht1, hsel⟩ := hsel C c agr hC hc hagr π cut a₂ ha
  refine ⟨ζ₀, τ₀, hz, hz1, ht, ht1, ?_⟩
  intro ζ τ a1 a2 a3 a4
  obtain ⟨T₀, hT, hsel⟩ := hsel ζ τ a1 a2 a3 a4
  obtain ⟨T₁, hT₁, hsmall₁⟩ := small_T (τ := τ / 32) (K := 1) (by positivity) one_pos
  refine ⟨min T₀ T₁, lt_min hT hT₁, ?_⟩
  intro T a7 a8
  obtain ⟨w₀, hw, hw1, hsel⟩ := hsel T a7 (a8.trans (min_le_left _ _))
  refine ⟨w₀, hw, hw1, ?_⟩
  intro w a9 a10 A₀ D₀ hA₀
  obtain ⟨δ₀, hδ, hsel⟩ := hsel w a9 a10 A₀ D₀ hA₀
  refine ⟨δ₀, hδ, ?_⟩
  intro d hd e1 e2 e3 e4 e5 e6 hmesh s₀ hs₀
  subst e3 e4
  obtain ⟨c₀, kf, p1, hsel⟩ := hsel d hd e1 e2 rfl rfl e5 e6 s₀ hs₀
  obtain ⟨Dsw, hcount⟩ := hcount 3 le_rfl C c agr hC hc hagr d hd
    (by simpa using hsmall₁ d.T a7 (a8.trans (min_le_right _ _))) s₀ kf c₀ p1
  obtain ⟨Bsel, mmin, b₀, k, D, q1, q2, q3, q4, hD1, hsel⟩ := hsel Dsw
  obtain ⟨N, A, hcount⟩ := hcount k ⌊Bsel⌋₊
  obtain ⟨Cpass, hCpass, hpass⟩ := hpass 3 le_rfl d hd cut a₂ ha
  obtain ⟨M, B', hB', _, hM1, hM, hnorm⟩ :=
    hnorm mmin (max Bsel Cpass) q2 (q1.trans (le_max_left _ _))
  let B := max (max Bsel B') (max (A : ℝ) 2)
  have hBB : Bsel ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB'B : B' ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hAB : (A : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2B : (2 : ℝ) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, c₀, b₀, k, D, N, by linarith, p1, q3, q4, hD1, ?_⟩
  intro b hb R' _ hR' hdiv U' K' g1 g2 g3 g4 g5 g6
  have hb1 : 1 ≤ b := q3.trans hb
  obtain ⟨sel', s1, s2, s3, hsel⟩ := hsel b hb R' hR' U' K' g1 g2 g3 g4 g5
  refine ⟨_, terminal_good (by omega) hd ha hmesh q2 hb1 q1 hBB hB' hB'B le_rfl hD1
    (square_le hAB h2B hD1) hM hnorm hcount g1 g4 g6 (hpass R' (by omega) b hb1).2 hCpass s1,
    endpointMatches_normalised le_rfl (fun j => (s1.1 j).1) (fun j => (s1.1 j).1) s2,
    endpointSymmetric_normalised (fun j => (s1.1 j).1) s3, ?_⟩
  intro R _ hR hm hRR U K Kbar u1 u2 u3 v1 v2 v3 u4 u5 u6
  obtain ⟨sel, t1, t2, t3⟩ := hsel R hR hRR U K Kbar u1 u2 u3 v1 v2 v3 u4 u5
  exact ⟨_, terminal_good (by omega) hd ha hmesh q2 hb1 q1 hBB hB' hB'B le_rfl hD1
    (square_le hAB h2B hD1) hM hnorm hcount u1 u4 u6 (hpass R (by omega) b hb1).2 hCpass t1,
    endpointMatches_normalised le_rfl (fun j => (t1.1 j).1) (fun j => (t1.1 j).1) t2,
    endpointMatches_normalised le_rfl (fun j => (t1.1 j).1) (fun j => (s1.1 j).1) t3⟩

end SigmaModel

