module

public import SigmaModel.Proofs.Stiff.ClockAssembly.Period
public import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# `Supplies` for fixed rules, P2:L2345–2350, L2976–3032
The profiles of the conditional data and a larger regularity constant do not matter; the constants
of the moves are common to all stages; the parts together give `Supplies`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel.ClockSupply

noncomputable section

variable {d : ℕ} {r : ClockRules d}

/-- `RegularEnergy` gives `Energies`: the output does not read the profiles. -/
theorem energies_of {trunc : PassProfile (1/32) (1/16)} {radial : PassProfile (1/4) (1/2)}
    {Creg rate Ch ch vh : ℝ}
    (h : ∀ (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2),
      ∃ b₀ Cexp cexp : ℝ, 1 ≤ b₀ ∧ 0 < Cexp ∧ 0 < cexp ∧
      ∀ (g : Grid), g.L = r.L → ∀ (D : ConditionalData g d),
        D.φ = r.φ → D.tests = r.t → D.trunc = trunc → D.radial = radial →
        HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
        D.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh r.M r.Ader r.j →
        ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → D.outputRegular θ ∧ ∃ K' : Matrix g.Y g.Y ℝ,
          StepRegular r.t.τ r.csp (θ*D.b) r.M r.M' r.p (D.output θ) K' ∧
          K'.transpose = K' ∧ (∀ Y, ∑ Z, K' Y Z = 0) ∧
          RegularJetErrors D θ Creg rate K' ∧ RegularFreeEnergyError D θ Cexp cexp rate)
    (hσ : 0 < r.t.σ) : r.Energies Creg rate Ch ch vh := by
  have hσ2 : 0 < r.t.σ^2 := by positivity
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2) (by linarith)
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨b₀, _, _, hb₀, -, -, h⟩ := h penCut wallCut
  refine ⟨b₀, hb₀, fun g hg D hφ ht hb hin θ hθ => ?_⟩
  obtain ⟨φ, t, b, I, S, Z, tr, ra, pc, wc⟩ := D
  simp only at hφ ht hb
  subst ht
  obtain ⟨h1, K', h2, h3, h4, h5, -⟩ := h g hg ⟨φ, r.t, b, I, S, Z, trunc, radial, penCut, wallCut⟩
    hφ rfl rfl rfl HEq.rfl rfl hb hin θ hθ.1 hθ.2
  exact ⟨h1, K', h2, h3, h4, h5⟩

/-- Larger regularity constants. -/
theorem input_mono {g : Grid} {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M M₁ Ader : ℕ → ℝ} {j : ℕ}
    (hM : ∀ m ≤ 8, 4 ≤ m → M m ≤ M₁ m)
    (h : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j) :
    D.Input c B a csp M' p Cc ac Ch ch vh M₁ Ader j := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨k1, k2, k3, k4⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ⟨k1, k2, k3, fun m hm hm8 I v hv q hq => ?_⟩, h7⟩
  obtain ⟨q1, q2⟩ := k4 m hm hm8 I v hv q hq
  exact ⟨q1.trans (mul_le_mul_of_nonneg_right (hM _ (by omega) (by omega))
    (Real.exp_pos _).le), q2⟩

/-- `GridIncrement` gives `Increments` for a margin above its threshold. -/
theorem increments_of {Mg Ch ch vh : ℝ} (hM : ∀ m ≤ 8, 4 ≤ m → r.M m ≤ Mg)
    (h : ∃ smin : ℕ, smin ≤ r.s₀ ∧ ∃ b₀ : ℝ, 1 ≤ b₀ ∧
      ∀ s₀ ≥ smin, ∀ g g' : Grid, g.L = r.L → g'.L = r.L →
      100*s₀ ≤ min g.coarse g'.coarse →
      ∀ (D : ConditionalData g d) (D' : ConditionalData g' d),
        D.φ = r.φ → D'.φ = r.φ → D.tests = r.t → D'.tests = r.t →
        D.b = D'.b → b₀ ≤ D.b →
        D.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => Mg) r.Ader r.j →
        D'.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => Mg) r.Ader r.j →
        ∀ same : Bool,
          (same = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
          (same = false → 4*g.fine ≤ g'.fine ∧ 4*g.coarse ≤ g'.coarse ∧
            g'.remainder = 0) →
          IncrementMatch same r.t.τ 1 r.η s₀ D.incoming.U D'.incoming.U →
          CentreAgreement D D' same (s₀/100) →
          HistoryIncrement D D' same Ch ch vh →
          ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
            IncrementMatch same r.t.τ 1 r.η s₀ (D.output θ) (D'.output θ)) :
    r.Increments Ch ch vh := by
  obtain ⟨smin, hsmin, b₀, hb₀, h⟩ := h
  exact ⟨b₀, hb₀, fun g g' hg hg' hs D D' h1 h2 h3 h4 h5 h6 h7 h8 same h9 h10 h11 h12 h13 θ hθ =>
    h r.s₀ hsmin g g' hg hg' hs D D' h1 h2 h3 h4 h5 h6 (input_mono hM h7) (input_mono hM h8)
      same h9 h10 h11 h12 h13 θ hθ.1 hθ.2⟩

/-- One choice of the constants of the moves for all stages, before the period. -/
theorem moves_of {P : PassConstants r.t.τ} {K : MoveConstants}
    (h1 : ForMoves fun ra C Q cD cP => (r.withMoves ra C Q cD cP).Systems P K)
    (h2 : ForMoves fun ra C Q cD cP => (r.withMoves ra C Q cD cP).Firsts)
    (h3 : ForMoves fun ra C Q cD cP => (r.withMoves ra C Q cD cP).Ends) :
    ∃ (ra : ℕ) (C : ℝ) (Q : ℕ) (cD cP : ℝ), 1 ≤ C ∧ 0 < cD ∧ 0 < cP ∧ ∀ a C₁ : ℝ,
      (withPeriod (r.withMoves ra C Q cD cP) a C₁).Systems P K ∧
      (withPeriod (r.withMoves ra C Q cD cP) a C₁).Firsts ∧
      (withPeriod (r.withMoves ra C Q cD cP) a C₁).Ends := by
  obtain ⟨ra, C, Q, c₀, hC, hc₀, h⟩ := h1.and (h2.and h3)
  obtain ⟨q1, q2, q3⟩ := h ra le_rfl C le_rfl Q le_rfl c₀ c₀ hc₀ le_rfl hc₀ le_rfl
  exact ⟨ra, C, Q, c₀, c₀, hC, hc₀, hc₀, fun a C₁ =>
    ⟨systems_period a C₁ q1, firsts_period a C₁ q2, ends_period a C₁ q3⟩⟩

/-- All parts together for fixed rules. -/
theorem supplies_of (hS : r.Sizes) (hL : r.LocalTests) (hP : r.Predictions) (hcen : r.Centres)
    {P : PassConstants r.t.τ} {K : MoveConstants} (hsys : r.Systems P K) (hstarts : r.Starts)
    (hends : r.Ends)
    {Creg rate vh Cinc ρ : ℝ} (hCreg : 0 < Creg) (hCL : Creg ≤ r.CL) (hrate : 4*r.csp < rate)
    (hvh : 0 < vh)
    (hcond : ∃ C₀ c₀ b₀ N₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ b₀ ∧
      ∀ Ch ch : ℝ, C₀ ≤ Ch → 0 < ch → ch ≤ c₀ →
      ∀ g g' : Grid, r.Pair g g' → N₀ ≤ g.coarse → ∀ b ≥ b₀,
      ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
        r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
      ∀ (T : TrialSystem (r.input P g I S)) (T' : TrialSystem (r.input P g' I' S')),
        r.SystemPair P K b (r.input P g I S) (r.input P g' I' S') T T' →
      ∃ (W : ℝ → ConditionalData g d) (W' : ℝ → ConditionalData g' d),
        r.Trial b I Ch ch vh (T.stage r.φ r.t P.cm b) W ∧
        r.Trial b I' Ch ch vh (T'.stage r.φ r.t P.cm b) W' ∧
        ∀ θ ∈ trialRange, ReferenceSymmetry r.t.τ ((W' θ).output θ))
    (hhist : ∃ C₀ c₀ b₀ N₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ b₀ ∧
      ∀ Ch ch : ℝ, C₀ ≤ Ch → 0 < ch → ch ≤ c₀ →
      ∀ g g' : Grid, r.Pair g g' → N₀ ≤ g.coarse → ∀ b ≥ b₀,
      ∀ (k : ℕ) (I : Incoming g (d+1)) (I' : Incoming g' (d+1)) (κ : Lattice → ℝ),
        r.Level k b I.U I.K I'.U I'.K κ → ∀ S S', r.CentrePair b I I' S S' →
      ∀ (T : TrialSystem (r.input P g I S)) (T' : TrialSystem (r.input P g' I' S')),
        r.SystemPair P K b (r.input P g I S) (r.input P g' I' S') T T' →
      ∀ θ ∈ trialRange, ∀ (W : ConditionalData g d) (W' : ConditionalData g' d),
        W.tests = r.t → W'.tests = r.t → W.b = b → W'.b = b →
        W.Z = (T.stage r.φ r.t P.cm b θ).Z → W'.Z = (T'.stage r.φ r.t P.cm b θ).Z →
        HistoryIncrement W W true Ch ch vh ∧ HistoryIncrement W' W' true Ch ch vh ∧
          HistoryIncrement W W' false Ch ch vh)
    (hE : ∀ Ch ch : ℝ, 0 < Ch → 0 < ch → r.Energies Creg rate Ch ch vh)
    (hI : ∀ Ch ch : ℝ, 0 < Ch → 0 < ch → r.Increments Ch ch vh)
    (hR : r.Ratios Creg rate Cinc ρ) (hSt : r.Strips Creg rate) : r.Supplies Cinc ρ := by
  obtain ⟨C₁, c₁, b₁, N₁, hC₁, hc₁, -, h1⟩ := hcond
  obtain ⟨C₂, c₂, b₂, N₂, -, hc₂, -, h2⟩ := hhist
  have h1' := h1 (max C₁ C₂) (min c₁ c₂) (le_max_left _ _) (lt_min hc₁ hc₂) (min_le_left _ _)
  have h2' := h2 (max C₁ C₂) (min c₁ c₂) (le_max_right _ _) (lt_min hc₁ hc₂) (min_le_right _ _)
  have hp : 0 < max C₁ C₂ := lt_max_of_lt_left hC₁
  have hm : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  exact ⟨hS, hL, hP, hstarts, hends, Creg, rate, max C₁ C₂, min c₁ c₂, vh, hCreg, hCL, hrate, hp,
    hm, hvh, trials_of hcen hsys h1' h2', hE _ _ hp hm, hI _ _ hp hm, hR, hSt⟩

/-! ### The parts which use small tests, in one order of choice -/

/-- Everything which `ForLocalTests` gives. -/
def LocalParts (r : ClockRules d) : Prop :=
  r.LocalTests ∧
  (r.LocalTests → r.Predictions → ∃ P : PassConstants r.t.τ, P.Positive ∧ r.Passes P) ∧
  (r.LocalTests → r.Predictions → ∀ P : PassConstants r.t.τ, P.Positive → r.Passes P →
    ∃ K : MoveConstants, K.Positive ∧ r.Families P K) ∧
  (r.LocalTests → ForMoves fun ra C P cD cP => (r.withMoves ra C P cD cP).Firsts) ∧
  (r.LocalTests → r.Predictions → ∃ K : MoveConstants, K.Positive ∧ r.EndFamilies K)

theorem localParts_of (h1 : ClockLocalTests.Stmt) (h2 : ClockPasses.Stmt)
    (h3 : ClockFamilies.Stmt) (h4 : ClockFirsts.Stmt) (h5 : ClockEndFamilies.Stmt) (hd : 2 ≤ d)
    {φ : ℝ → ℝ} (hφ : IsBump φ) : ForLocalTests d φ LocalParts :=
  (h1 d hd φ hφ).and ((h2 d hd φ hφ).and ((h3 d hd φ hφ).and ((h4 d hd φ hφ).and
    (h5 d hd φ hφ))))

theorem sizes_period (h : r.Sizes) (ra : ℕ) (C : ℝ) (Q : ℕ) (cD cP a C₁ : ℝ) :
    (withPeriod (r.withMoves ra C Q cD cP) a C₁).Sizes :=
  ⟨h.bump, h.width, h.entry, h.space, h.increment, h.history, h.strip, h.precision, h.side,
    h.errors, h.regular, h.centres, h.margin, h.chords⟩

theorem localTests_period (h : r.LocalTests) (ra : ℕ) (C : ℝ) (Q : ℕ) (cD cP a C₁ : ℝ) :
    (withPeriod (r.withMoves ra C Q cD cP) a C₁).LocalTests :=
  ⟨h.valid, h.guards, h.reserved, h.mesh, h.small⟩

/-- The constants of the moves for all stages, before the period, with all properties of the
resulting rules which depend on them. -/
theorem exists_moves (h1 : ClockSystems.Stmt) (h2 : ClockEnds.Stmt) (hd : 2 ≤ d)
    (hS : r.Sizes) (hQ : LocalParts r) (hP : r.Predictions) :
    ∃ (ra : ℕ) (C : ℝ) (Q : ℕ) (cD cP : ℝ), 1 ≤ C ∧ 0 < cD ∧ 0 < cP ∧
      ∃ (P : PassConstants r.t.τ) (K : MoveConstants), P.Positive ∧ K.Positive ∧ ∀ a C₁ : ℝ,
        (withPeriod (r.withMoves ra C Q cD cP) a C₁).Sizes ∧
        (withPeriod (r.withMoves ra C Q cD cP) a C₁).LocalTests ∧
        (withPeriod (r.withMoves ra C Q cD cP) a C₁).Predictions ∧
        (withPeriod (r.withMoves ra C Q cD cP) a C₁).Systems P K ∧
        (withPeriod (r.withMoves ra C Q cD cP) a C₁).Firsts ∧
        (withPeriod (r.withMoves ra C Q cD cP) a C₁).Ends := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := hQ
  obtain ⟨P, hPp, hPa⟩ := q2 q1 hP
  obtain ⟨K, hKp, hF⟩ := q3 q1 hP P hPp hPa
  obtain ⟨K', hKp', hF'⟩ := q5 q1 hP
  obtain ⟨ra, C, Q, cD, cP, hC, hcD, hcP, h⟩ := moves_of
    (h1 d hd r hS q1 hP P K hPp hKp hPa hF) (q4 q1) (h2 d hd r hS q1 hP K' hKp' hF')
  exact ⟨ra, C, Q, cD, cP, hC, hcD, hcP, P, K, hPp, hKp, fun a C₁ =>
    ⟨sizes_period hS ra C Q cD cP a C₁, localTests_period q1 ra C Q cD cP a C₁, hP, h a C₁⟩⟩

/-- The margin s₀ is above two thresholds, and is logarithmic in δ. -/
theorem margin_bound {A Cm l X : ℝ} {j smin : ℕ} (hA : 0 < A) (hCm : 0 < Cm) (hl : 0 ≤ l)
    (hX : 1 ≤ X) (hj : (j : ℝ) ≤ A*X) (hs : (smin : ℝ) ≤ A*X) :
    ((max smin ⌈Cm*(1+j+l)⌉₊ : ℕ) : ℝ) ≤ (A + Cm*(1+A+l) + 1)*X := by
  have h0 : 0 ≤ Cm*(1+j+l) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : Cm*(1+j+l) ≤ Cm*(1+A+l)*X := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCm.le
    nlinarith
  have h3 : 0 ≤ Cm*(1+A+l)*X := by positivity
  have h4 : 0 ≤ A*X := by positivity
  rw [Nat.cast_max]
  refine max_le ?_ ?_ <;> nlinarith

end
end SigmaModel.ClockSupply
