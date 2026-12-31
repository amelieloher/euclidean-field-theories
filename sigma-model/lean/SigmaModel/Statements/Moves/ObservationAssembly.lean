module

public import SigmaModel.Statements.Moves.ObservationSelectors
public import SigmaModel.Statements.Moves.SupportedCounts
public import SigmaModel.Statements.Compact.Tests

/-! p.cpt.moves, p.cpt.descent, l.cpt.count (P2:L1509–1536, L1752–1769). Observation assembly. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.Compact

/-! ### Monotonicity in the constant -/

theorem smoothBound.mono {X E : Type*} [Fintype X] {n : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Config X n → E} {m : ℕ} {C C' : ℝ} (h : smoothBound F m C)
    (hC : C ≤ C') : smoothBound F m C' :=
  ⟨h.1, fun q k hk => (h.2 q k hk).trans hC⟩

theorem powerBound {b C C' : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (h : C ≤ C') :
    C * b ^ C ≤ C' * b ^ C' :=
  mul_le_mul h (Real.rpow_le_rpow_of_exponent_le hb h) (Real.rpow_nonneg (by linarith) _)
    (hC.trans h)

section
variable {X Y B : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}
  {j : MoveRule X Y B block obs n}

theorem MoveRule.WeightBounds.mono [Fintype X] [Fintype Y] {b C C' : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C)
    (h : C ≤ C') (hj : j.WeightBounds b C) : j.WeightBounds b C' :=
  ⟨hj.1.mono (powerBound hb hC h), fun r mark => (hj.2.1 r mark).trans h,
    fun mark => (hj.2.2.1 mark).mono (powerBound hb hC h), hj.2.2.2⟩

theorem MoveRule.SmoothMaps.mono [Fintype X] [Fintype Y] {C C' : ℝ} (hC : 0 < C)
    (h : C ≤ C') (hj : j.SmoothMaps C) : j.SmoothMaps C' := by
  have hi : C'⁻¹ ≤ C⁻¹ := inv_anti₀ hC h
  refine ⟨fun mark => ?_, hj.2⟩
  obtain ⟨h1, h2, h3⟩ := hj.1 mark
  exact ⟨h1.mono h, h2.mono h, fun r => ⟨hi.trans (h3 r).1, (h3 r).2.1.trans h,
    hi.trans (h3 r).2.2.1, (h3 r).2.2.2.trans h⟩⟩

theorem MoveRule.PathMaps.mono [Fintype X] [Fintype Y] {C C' : ℝ} (h : C ≤ C')
    (hj : j.PathMaps C) : j.PathMaps C' := by
  obtain ⟨h1, h2, h3, h4⟩ := hj
  refine ⟨h1, fun mark t h0 h1 => ?_, h3, fun mark r s t a b c d x =>
    (h4 mark r s t a b c d x).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩
  obtain ⟨f, g, a, b, c, d, e, i⟩ := h2 mark t h0 h1
  exact ⟨f, g, a, b, c, d, e, fun r => (i r).trans h⟩

theorem MoveRule.PathDescent.mono {A : j.State → ℝ} {S : Set j.State} {b C C' c : ℝ} (hb : 1 ≤ b)
    (h : C ≤ C') (hj : j.PathDescent A S b C c) : j.PathDescent A S b C' c := by
  intro r mark hr hS t h0 h1
  obtain ⟨a, e⟩ := hj r mark hr hS t h0 h1
  refine ⟨a, e.trans ?_⟩
  have : 0 ≤ b ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have : C * b ^ (-1 / 2 : ℝ) * t ≤ C' * b ^ (-1 / 2 : ℝ) * t := by gcongr
  linarith

theorem PassRatioRegular.mono [Fintype X] [Fintype Y] {P : ℝ → Config X n × Config Y n → ℝ}
    {b C C' : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (h : C ≤ C') (hP : PassRatioRegular P b C) :
    PassRatioRegular P b C' :=
  ⟨fun θ hθ => ⟨(hP.1 θ hθ).1, (hP.1 θ hθ).2.mono (powerBound hb hC h)⟩, hP.2.1, hP.2.2⟩

/-! ### The normalised rule keeps the certificates of its selector -/

theorem support_normalised {M : ℝ → ℝ} {P : ℝ → j.State → ℝ} (θ : ℝ)
    (hsel : j.IsSelector) :
    ((j.normalised M P).ruleAt θ).support ⊆ j.support := by
  refine closure_mono fun z hz => ?_
  have hz' : 0 < (1 - P θ z.1) * j.fail z / M (j.mass z.1) := hz
  refine lt_of_le_of_ne (hsel.2.2.2.2.2.2.2.2 z) fun h0 => ?_
  rw [← h0] at hz'
  simp at hz'

theorem local_normalised {M : ℝ → ℝ} {P : ℝ → j.State → ℝ} (θ : ℝ) (hl : j.Local)
    (hP : ∀ r r' : j.State, (∀ x, block x ∈ j.patch → r.1 x = r'.1 x) →
      (∀ y, obs y ∈ j.patch → r.2 y = r'.2 y) → P θ r = P θ r') :
    ((j.normalised M P).ruleAt θ).Local := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  refine ⟨h1, h2, h3, fun r r' hx hy => ?_⟩
  obtain ⟨-, k2, k3, k4⟩ := h4 r r' hx hy
  have hm : j.mass r = j.mass r' := by
    unfold MoveRule.mass
    exact integral_congr_ae (Filter.Eventually.of_forall k2)
  refine ⟨?_, fun mark => ?_, k3, k4⟩
  · change 1 - (1 - P θ r) * j.mass r / M (j.mass r) = 1 - (1 - P θ r') * j.mass r' / M (j.mass r')
    rw [hm, hP r r' hx hy]
  · change (1 - P θ r) * j.fail (r, mark) / M (j.mass r) =
      (1 - P θ r') * j.fail (r', mark) / M (j.mass r')
    rw [hm, hP r r' hx hy, k2 mark]

theorem mass_transport {X' Y' B' : Type*} [DecidableEq B'] {block' : X' → B'} {obs' : Y' → B'}
    {j' : MoveRule X' Y' B' block' obs' n} [BorelSpace j.Mark] [BorelSpace j'.Mark]
    (e : j.Mark ≃ₜ j'.Mark) (he : MeasurePreserving e j.reference j'.reference)
    (r : j.State) (r' : j'.State) (h : ∀ mark, j.fail (r, mark) = j'.fail (r', e mark)) :
    j.mass r = j'.mass r' := by
  unfold MoveRule.mass
  rw [← he.integral_comp e.measurableEmbedding (fun mark => j'.fail (r', mark))]
  exact integral_congr_ae (Filter.Eventually.of_forall h)

theorem equivariant_normalised {M : ℝ → ℝ} {P : ℝ → j.State → ℝ} (θ : ℝ)
    (hsel : j.IsSelector) (he : j.RotationEquivariant)
    (hP : ∀ (a : Amb n ≃ₗᵢ[ℝ] Amb n) r, P θ (rotConfig a r.1, rotConfig a r.2) = P θ r) :
    ((j.normalised M P).ruleAt θ).RotationEquivariant := by
  have := hsel.2.2.1
  intro a
  obtain ⟨e, he1, he2⟩ := he a
  refine ⟨e, he1, fun r mark => ?_⟩
  have hm : j.mass r = j.mass (rotConfig a r.1, rotConfig a r.2) :=
    mass_transport e he1 r _ fun mark => (he2 r mark).2.2.1.symm
  obtain ⟨-, k2, k3, k4⟩ := he2 r mark
  refine ⟨?_, k2, ?_, k4⟩
  · change 1 - (1 - P θ (rotConfig a r.1, rotConfig a r.2)) *
      j.mass (rotConfig a r.1, rotConfig a r.2)
        / M (j.mass (rotConfig a r.1, rotConfig a r.2)) = 1 - (1 - P θ r) * j.mass r / M (j.mass r)
    rw [← hm, hP]
  · change (1 - P θ (rotConfig a r.1, rotConfig a r.2)) *
        j.fail ((rotConfig a r.1, rotConfig a r.2), e mark)
        / M (j.mass (rotConfig a r.1, rotConfig a r.2)) =
        (1 - P θ r) * j.fail (r, mark) / M (j.mass r)
    rw [← hm, hP]
    congr 2

theorem pass_normalised {M : ℝ → ℝ} {P : ℝ → j.State → ℝ} (θ : ℝ) {mmin : ℝ} (hm : 0 < mmin)
    (hM : ∀ t, mmin ≤ t → M t = t) (r : j.State)
    (h : P θ r = 1 ∨ mmin ≤ j.mass r) : ((j.normalised M P).ruleAt θ).pass r = P θ r := by
  change 1 - (1 - P θ r) * j.mass r / M (j.mass r) = P θ r
  rcases h with h | h
  · simp [h]
  · rw [hM _ h, mul_div_cancel_right₀ _ (by linarith)]
    ring

end
end SigmaModel.Compact

namespace SigmaModel

/-! ### The extended pass on the running domain -/

theorem extendedPass_eq {g : Grid} {n : ℕ} (A : Allocation g) (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)) (r : ℕ) (b θ : ℝ)
    (S : Config g.Y n → Config g.X n) (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n)
    (hV : V ∈ chart (d.τ / 4)) (hq : ∀ Y, 3 / 4 < ‖g.mean φ q Y‖) :
    A.extendedPass φ d cτ cm r b θ S j q V = A.pass φ d b θ q V (S V) j := by
  have h1 : g.passGuard φ cτ cm r j q V = 1 := by
    unfold Grid.passGuard
    rw [Finset.prod_eq_one, Finset.prod_eq_one, one_mul]
    · intro Y _
      exact cm.one _ (by linarith [hq Y])
    · intro e _
      split_ifs
      · exact cτ.one _ (hV e).le
      · rfl
  simp [Allocation.extendedPass, extendPass, h1]

/-! ### One grid -/

theorem ObservationMoveInput.Valid.smaller {n : ℕ} {a : ObservationMoveInput n} {φ d cτ cm}
    {L s₀ k₀ D D' : ℕ} {C c cstar Cstar csp agr Cpass b θ : ℝ} (hD : D' ≤ D)
    (h : a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b θ) :
    a.Valid φ d cτ cm L s₀ k₀ D' C c cstar Cstar csp agr Cpass b θ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, le_trans (by gcongr) h3, h4⟩

theorem ratios_good {n : ℕ} (hn : 3 ≤ n)
    (hjets : CompactPassRatioJets.Stmt)
    {a : ObservationMoveInput n} {φ : ℝ → ℝ} {d : Tests} (hd : d.Valid)
    {cτ : PassProfile (d.τ / 4) (d.τ / 2)} {cm : PassProfile (1 / 4) (1 / 2)}
    {L s₀ k₀ kf k D Dsel Dsw N A : ℕ}
    {C c cstar Cstar csp agr Cpass b Bsel B B' c₀ cpath cnoise mmin : ℝ} {M : ℝ → ℝ} {paths : Bool}
    (hmmin : 0 < mmin) (hb : 1 ≤ b) (hBsel : 1 ≤ Bsel) (hCpass : 1 ≤ Cpass)
    (hBB : Bsel ≤ B) (hB'B : B' ≤ B) (hB' : 1 ≤ B') (hD : Dsel ≤ D) (hD1 : 1 ≤ D)
    (hA : (A : ℝ) * (D : ℝ) ^ 2 ≤ B * (D : ℝ) ^ B)
    (hM : ∀ t, mmin ≤ t → M t = t)
    (hnorm : ∀ (X Y B : Type) [Fintype X] [Fintype Y] [DecidableEq B] (block : X → B) (obs : Y → B)
      (n : ℕ) (j : MoveRule X Y B block obs n) (P : ℝ → j.State → ℝ) (b : ℝ), 1 ≤ b →
      j.IsSelector → j.WeightBounds b (max Bsel Cpass) → PassRatioRegular P b (max Bsel Cpass) →
      (j.normalised M P).ContinuousJets ∧
      ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2,
        ((j.normalised M P).ruleAt θ).Normalized ∧
        ((j.normalised M P).ruleAt θ).WeightBounds b B')
    (hcount : ∀ g : Grid, g.Legal → g.L = L → MoveTruncation (R := g.fine) (n := n) d →
      ∀ U : Config g.X n → ℝ, IsRegularEnergy d.τ C c U → IncrementMatch true d.τ C agr s₀ U U →
      ∀ (J : Type) [Fintype J] [DecidableEq J]
        (rules : J → MoveRule g.X g.Y g.Y g.index id n) (paths : Bool) (D : ℕ), 1 ≤ D →
        (∀ j, (rules j).moving.Nonempty ∧ (rules j).moving ⊆ ball (rules j).centre k ∧
          (rules j).patch ⊆ ball (rules j).centre D ∧
          (rules j).SpinMoves d U kf Dsw c₀ paths ∧
          g.NoiseMoves φ d (rules j) cnoise paths) →
        (∀ x, (Finset.univ.filter fun j => x ∈ (rules j).moving).card ≤ ⌊Bsel⌋₊) →
        RuleFamilyCounts rules
          {r | Ecut d.rate r.1 ≤ 3 * d.T ∧ ∀ Y, g.noiseChord φ r.1 r.2 Y ≤ 2 * d.ν₀}
          (g.running φ d) paths N (A * D ^ 2))
    (hmeans : ∀ (q : Config a.g.X n) (V : Config a.g.Y n), Ecut d.rate q ≤ 6 * d.T →
        (∀ Y, 3 / 4 < ‖a.g.mean φ q Y‖) ∧
        ((∀ Y, a.g.noiseChord φ q V Y ≤ 2 * d.ν₀) → V ∈ chart (d.τ / 4)))
    (hvalid : ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 →
      a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b θ)
    {sel : a.Rules}
    (hsel : a.Selectors φ d cτ cm b Bsel c₀ cpath cnoise mmin k k₀ kf Dsel Dsw paths sel) :
    let P := fun (j : a.g.TestLabel) (θ : ℝ) =>
      (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j
    let ratios := fun j => (sel j).normalised M (P j)
    (∀ j, (ratios j).ContinuousJets) ∧
    ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 →
      a.Good φ d cτ cm b θ B c₀ cpath cnoise k D N paths (fun j => (ratios j).ruleAt θ) := by
  intro P ratios
  obtain ⟨hs1, hs2, hs3⟩ := hsel
  have hBpos : (0 : ℝ) ≤ Bsel := by linarith
  have hreg : ∀ j, PassRatioRegular (P j) b (max Bsel Cpass) := fun j =>
    (hjets n hn φ d hd cτ cm a b Cpass k₀ hb hCpass
      (fun θ hθ => (hvalid θ hθ.1 hθ.2).2.2.2.2.2.2.1) j).mono hb (by linarith) (le_max_right _ _)
  have hN := fun j => hnorm _ _ _ _ _ n (sel j) (P j) b hb (hs1 j).1
    ((hs1 j).2.2.2.2.2.1.mono hb hBpos (le_max_left _ _)) (hreg j)
  refine ⟨fun j => (hN j).1, fun θ h0 h1 => ?_⟩
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hvalid θ h0 h1
  obtain ⟨v6, v7, v8⟩ := v6
  have hrun : ∀ j, ∀ r ∈ a.g.running φ d, ((ratios j).ruleAt θ).pass r = P j θ r := by
    intro j r hr
    refine pass_normalised θ hmmin hM r ?_
    by_cases hp : P j θ r = 1
    · exact Or.inl hp
    · right
      have hlt : P j θ r < 1 := lt_of_le_of_ne ((v7 j).1 r).2 hp
      exact (hs2 j).2.2.2.2.2.2 r hr (v8 r hr j hlt)
  have hsub := fun j => support_normalised (M := M) (P := P j) θ (hs1 j).1
  have hball : ∀ (Y : a.g.Y), ball Y Dsel ⊆ ball Y D := by
    intro Y x hx
    simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx ⊢
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hx
    refine ⟨(u + (D - Dsel), v + (D - Dsel)),
      ⟨by dsimp at hu ⊢; omega, by dsimp at hv ⊢; omega⟩, ?_⟩
    ext <;> · push_cast [Nat.cast_sub hD]; simp; ring
  have hnoise : ∀ j, a.g.NoiseMoves φ d ((ratios j).ruleAt θ) cnoise paths :=
    fun j r mark hr => (hs2 j).2.2.2.2.1 r mark (hsub j hr)
  refine ⟨⟨fun j => (hs1 j).1.2.2.2.1, fun j => ?_, fun x => (hs3 x).trans hBB⟩,
    ?_, fun j => ?_, ?_⟩
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hs1 j
    refine ⟨((hN j).2 θ ⟨h0, h1⟩).1, ?_, s3, ?_, s5.mono (by linarith) hBB,
      ((hN j).2 θ ⟨h0, h1⟩).2.mono hb (by linarith) hB'B, s7, s8, s9, s10.trans (hball _), s11,
      s13, hrun j⟩
    · exact local_normalised θ s2 fun r r' hx hy => (v7 j).2.2.2 r r'
        (fun x hx' => hx x (s12 hx')) (fun y hy' => hy y (s12 hy'))
    · exact equivariant_normalised θ s1 s4 (v7 j).2.1
  · intro j r hr
    rw [hrun j r hr]
    obtain ⟨m1, m2⟩ := hmeans r.1 r.2 hr.1
    exact extendedPass_eq a.A φ d cτ cm _ b θ a.S j r.1 r.2 (m2 hr.2) m1
  · obtain ⟨t1, t2, t3, _, _, t6, _⟩ := hs2 j
    exact ⟨fun r mark hr => t1 r mark (hsub j hr), fun r mark hr => t2 r mark (hsub j hr),
      fun hp => ⟨(t3 hp).1.mono hBB, fun r mark hr => (t3 hp).2.mono hb hBB r mark (hsub j hr)⟩,
      hnoise j, t6⟩
  · have hc := hcount a.g v1 v2 v5 a.I.U v4.1 v4.2.2.2.2 a.g.TestLabel
      (fun j => (ratios j).ruleAt θ) paths D hD1
      (fun j => ⟨(hs1 j).2.2.2.2.2.2.2.1,
        (hs1 j).2.2.2.2.2.2.1 ▸ (hs1 j).2.2.2.2.2.2.2.2.1,
        (hs1 j).2.2.2.2.2.2.1 ▸ (hs1 j).2.2.2.2.2.2.2.2.2.1.trans (hball _),
        fun r mark hr => (hs2 j).2.2.2.1 r mark (hsub j hr), hnoise j⟩)
      (fun x => Nat.le_floor (hs3 x))
    intro r hr word hw
    obtain ⟨c1, c2, c3, c4⟩ := hc r hr word hw
    refine ⟨c1, c2, fun hre j => (c3 hre j).trans ?_, c4⟩
    have : ((A * D ^ 2 : ℕ) : ℝ) ≤ ⌈B * (D : ℝ) ^ B⌉₊ := by
      push_cast
      exact hA.trans (Nat.le_ceil _)
    exact_mod_cast this

/-! ### Two grids, and the symmetries of the reference -/

theorem rulesAgree_normalised {X Y X' Y' : Type*} {R R' n : ℕ} [NeZero R] [NeZero R']
    {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
    {m : Match A A' s} (Q : RulePatchMap block obs block' obs' m)
    {j : MoveRule X Y (Site R R) block obs n} {j' : MoveRule X' Y' (Site R' R') block' obs' n}
    (hj : j.IsSelector) (hj' : j'.IsSelector) {paths : Bool}
    {M : ℝ → ℝ} {P : ℝ → j.State → ℝ} {P' : ℝ → j'.State → ℝ} (θ : ℝ)
    (h : Q.rulesAgree j j' paths) (hP : ∀ r r', Q.agree r r' → P θ r = P' θ r') :
    Q.rulesAgree ((j.normalised M P).ruleAt θ) ((j'.normalised M P').ruleAt θ) paths := by
  have := hj.2.2.1
  have := hj'.2.2.1
  obtain ⟨h1, h2, h3, h4, e, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, e, h5, h6, fun r r' hr => ?_⟩
  obtain ⟨-, k⟩ := h7 r r' hr
  have hm : j.mass r = j'.mass r' := mass_transport e h5 r r' fun mark => (k mark).1
  refine ⟨?_, fun mark => ⟨?_, (k mark).2⟩⟩
  · change 1 - (1 - P θ r) * j.mass r / M (j.mass r) =
      1 - (1 - P' θ r') * j'.mass r' / M (j'.mass r')
    rw [hm, hP r r' hr]
  · change (1 - P θ r) * j.fail (r, mark) / M (j.mass r) =
      (1 - P' θ r') * j'.fail (r', e mark) / M (j'.mass r')
    rw [hm, hP r r' hr, (k mark).1]

theorem matches_normalised {n : ℕ} {a a' : ObservationMoveInput n} {φ : ℝ → ℝ} {d : Tests}
    {cτ : PassProfile (d.τ / 4) (d.τ / 2)} {cm : PassProfile (1 / 4) (1 / 2)}
    {b : ℝ} {D Dsel : ℕ} (hD : Dsel ≤ D) {paths same : Bool} {M : ℝ → ℝ}
    {sel : a.Rules} {sel' : a'.Rules} (hs : ∀ j, (sel j).IsSelector)
    (hs' : ∀ j, (sel' j).IsSelector)
    (h : a.SelectorsMatch a' φ d cτ cm b Dsel paths same sel sel') (θ : ℝ) :
    a.Matches a' φ d cτ cm b θ D paths same
      (fun j => ((sel j).normalised M fun θ =>
        (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j).ruleAt θ)
      (fun j => ((sel' j).normalised M fun θ =>
        (a'.g.movePassData φ d cτ cm b θ a'.A a'.S a'.j₀ a'.M).pass j).ruleAt θ) := by
  intro j j' s hsD hne m hm Q hQ hpass
  exact rulesAgree_normalised Q (hs j) (hs' j') θ (h j j' s (by omega) hne m hm Q hQ) hpass

theorem symmetric_normalised {n : ℕ} {a : ObservationMoveInput n} {φ : ℝ → ℝ} {d : Tests}
    {cτ : PassProfile (d.τ / 4) (d.τ / 2)} {cm : PassProfile (1 / 4) (1 / 2)}
    {b : ℝ} {paths : Bool} {M : ℝ → ℝ}
    {sel : a.Rules} (hs : ∀ j, (sel j).IsSelector)
    (h : a.SelectorsSymmetric φ d cτ cm b paths sel) (θ : ℝ) :
    a.Symmetric φ d cτ cm b θ paths
      (fun j => ((sel j).normalised M fun θ =>
        (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j).ruleAt θ) := by
  intro σ f hσ j j' hpatch hpass
  let act := fun r : Config a.g.X n × Config a.g.Y n => (r.1 ∘ f.symm, r.2 ∘ σ.symm)
  obtain ⟨h1, h2, e, h3, h4, h5⟩ := h σ f hσ j j' hpatch (fun _ => rfl)
  have := (hs j).2.2.1
  have := (hs j').2.2.1
  refine ⟨h1, h2, e, h3, h4, fun r => ?_⟩
  obtain ⟨-, k⟩ := h5 r
  have hm : (sel j).mass r = (sel j').mass (act r) :=
    mass_transport e h3 r (act r) fun mark => (k mark).1.symm
  refine ⟨?_, fun mark => ⟨?_, (k mark).2⟩⟩
  · change 1 - (1 - (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j' (act r)) *
        (sel j').mass (act r) / M ((sel j').mass (act r)) =
      1 - (1 - (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j r) *
        (sel j).mass r / M ((sel j).mass r)
    rw [← hm, hpass r]
  · change (1 - (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j' (act r)) *
        (sel j').fail (act r, e mark) / M ((sel j').mass (act r)) =
      (1 - (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j r) *
        (sel j).fail (r, mark) / M ((sel j).mass r)
    rw [← hm, hpass r]
    congr 2
    exact (k mark).1

/-! ### Constants -/

theorem small_T {τ K : ℝ} (hτ : 0 < τ) (hK : 0 < K) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ → K * (8 * T) ^ (1 / p) < τ := by
  have hp : 0 < p := by norm_num [p]
  refine ⟨(τ / (2 * K)) ^ p / 8, by positivity, fun T h0 h1 => ?_⟩
  have h : (8 * T) ^ (1 / p) ≤ τ / (2 * K) := by
    calc (8 * T) ^ (1 / p) ≤ ((τ / (2 * K)) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = τ / (2 * K) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one]
  calc K * (8 * T) ^ (1 / p) ≤ K * (τ / (2 * K)) := by gcongr
    _ = τ / 2 := by field_simp
    _ < τ := by linarith

theorem square_le {A D : ℕ} {B : ℝ} (hA : (A : ℝ) ≤ B) (hB : 2 ≤ B) (hD : 1 ≤ D) :
    (A : ℝ) * (D : ℝ) ^ 2 ≤ B * (D : ℝ) ^ B := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h2 : (D : ℝ) ^ (2 : ℕ) ≤ (D : ℝ) ^ B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast hB)
  exact mul_le_mul hA h2 (by positivity) (by linarith)

/-- P2:L1509–1536 for n≥4 at an observation. -/
theorem observationMatchedMoves
    (hnorm : CompactSelectorNormalization.Stmt) (hjets : CompactPassRatioJets.Stmt)
    (hcount : CompactSupportedCounts.Stmt) (hmeans : CompactRunningMeans.Stmt)
    (hsel : CompactObservationSelectors.Stmt) : CompactObservationMatchedMoves.Stmt := by
  intro n hn φ hφ L hL C c cstar Cstar csp agr hC hc hcs hCs hsp hagr π
  obtain ⟨τc, hτc, hτc1, hcount⟩ := hcount n (by omega) φ hφ L hL
  obtain ⟨ζ₀, τs, hz, hz1, hts, hts1, hsel⟩ :=
    hsel n hn φ hφ L hL C c cstar Cstar csp agr hC hc hcs hCs hsp hagr π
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
  intro w a9 a10
  obtain ⟨δ₀, hδ, hsel⟩ := hsel w a9 a10
  refine ⟨δ₀, hδ, ?_⟩
  intro d hd e1 e2 e3 e4 e5 e6 e7 cτ cm s₀ k₀ Cpass hCpass
  subst e3 e4 e6
  obtain ⟨c₀, cpath, cnoise, kf, p1, p2, p3, hsel⟩ := hsel d hd e1 e2 rfl rfl e5 rfl e7 cτ cm s₀ k₀
  obtain ⟨Dsw, hcount⟩ := hcount C c agr hC hc hagr d hd (a4.trans (min_le_left _ _))
    (by simpa using hsmall₁ d.T a7 hTb) s₀ kf c₀ cnoise p1 p3
  obtain ⟨Bsel, mmin, b₀, k, q1, q2, q3, q4, hsel⟩ := hsel Dsw
  obtain ⟨N, A, hcount⟩ := hcount k ⌊Bsel⌋₊
  obtain ⟨M, B', hB', _, hM1, hM, hnorm⟩ :=
    hnorm mmin (max Bsel Cpass) q2 (q1.trans (le_max_left _ _))
  let B := max (max Bsel B') (max (A : ℝ) 2)
  have hBB : Bsel ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB'B : B' ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hAB : (A : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2B : (2 : ℝ) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, c₀, cpath, cnoise, b₀, k, N, by linarith, p1, p2, p3, q3, q4, ?_⟩
  intro b hb D ref hvref hrem hsym
  have hb1 : 1 ≤ b := q3.trans hb
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hD : ⌈Bsel * (1 + Real.log b)⌉₊ ≤ D := Nat.ceil_mono (by gcongr)
  have hD1 : 1 ≤ D := Nat.one_le_ceil_iff.mpr (by positivity)
  have hhalf : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hmean : ∀ g : Grid, g.Legal → g.L = L → ∀ (q : Config g.X n) (V : Config g.Y n),
      Ecut d.rate q ≤ 6 * d.T → (∀ Y, 3 / 4 < ‖g.mean φ q Y‖) ∧
        ((∀ Y, g.noiseChord φ q V Y ≤ 2 * d.ν₀) → V ∈ chart (d.τ / 4)) := by
    intro g hg hgL
    refine hmeans d hd g hg (by omega) ?_ n (by omega)
    have := hsmall₂ d.T a7 hTc
    rw [hgL]
    linarith
  obtain ⟨selRef, s1, s2, s3, hsel⟩ := hsel b hb Cpass ref
    ((hvref 1 hhalf (by norm_num)).smaller hD) hrem hsym
  have hgood := ratios_good (by omega) hjets hd q2 hb1 q1 hCpass hBB hB'B hB' hD hD1
    (square_le hAB h2B hD1) hM hnorm hcount (hmean ref.g (hvref 1 hhalf (by norm_num)).1
      (hvref 1 hhalf (by norm_num)).2.1) hvref s1
  refine ⟨selRef, _, ⟨hgood.1, fun θ h0 h1 => ⟨hgood.2 θ h0 h1,
    matches_normalised hD (fun j => (s1.1 j).1) (fun j => (s1.1 j).1) s2 θ,
    symmetric_normalised (fun j => (s1.1 j).1) s3 θ⟩⟩, ?_⟩
  intro a hva hle hinc
  obtain ⟨sel, u1, u2, u3⟩ := hsel a ((hva 1 hhalf (by norm_num)).smaller hD) hle hinc
  have hgood := ratios_good (by omega) hjets hd q2 hb1 q1 hCpass hBB hB'B hB' hD hD1
    (square_le hAB h2B hD1) hM hnorm hcount (hmean a.g (hva 1 hhalf (by norm_num)).1
      (hva 1 hhalf (by norm_num)).2.1) hva u1
  exact ⟨sel, _, hgood.1, fun θ h0 h1 => ⟨hgood.2 θ h0 h1,
    matches_normalised hD (fun j => (u1.1 j).1) (fun j => (u1.1 j).1) u2 θ,
    matches_normalised hD (fun j => (u1.1 j).1) (fun j => (s1.1 j).1) u3 θ⟩⟩

end SigmaModel

