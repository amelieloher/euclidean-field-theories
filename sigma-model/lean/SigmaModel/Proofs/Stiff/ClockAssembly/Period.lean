module

public import SigmaModel.Proofs.Stiff.ClockAssembly.Step

/-!
# The constants of the period do not enter one step
The rules contain the factor `a` of the period and the constant `C₁` of the clock, which are chosen
after the constants of the moves. No property of one stage reads them. The predicates are
structures over the rules, so this is proved field by field.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel.ClockSupply

noncomputable section

variable {d : ℕ}

/-- The rules with other constants of the period. -/
abbrev withPeriod (r : ClockRules d) (a C₁ : ℝ) : ClockRules d :=
  { r with a := a, C₁ := C₁ }

variable {r : ClockRules d} (a C₁ : ℝ)

theorem pair_period {g g' : Grid} (h : r.Pair g g') : (withPeriod r a C₁).Pair g g' :=
  ⟨h.legal, h.block, h.reference, h.room, h.margin⟩

theorem level_period {k : ℕ} {b : ℝ} {R R' : ℕ} [NeZero R] [NeZero R']
    {U : Config (Site R R) (d+1) → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    {U' : Config (Site R' R') (d+1) → ℝ} {K' : Matrix (Site R' R') (Site R' R') ℝ}
    {κ : Lattice → ℝ} (h : r.Level k b U K U' K' κ) :
    (withPeriod r a C₁).Level k b U K U' K' κ :=
  ⟨h.actual, h.reference, h.symmetry, h.pair, h.bound, h.kernel, h.strip, h.affine, h.jets,
    h.first⟩

theorem centrePair_period {g g' : Grid} {b : ℝ} {I : Incoming g (d+1)} {I' : Incoming g' (d+1)}
    {S : Config g.Y (d+1) → Config g.X (d+1)} {S' : Config g'.Y (d+1) → Config g'.X (d+1)}
    (h : r.CentrePair b I I' S S') : (withPeriod r a C₁).CentrePair b I I' S S' :=
  ⟨h.actual, h.reference, h.symmetric, h.agree⟩

theorem stage_period {g : Grid} {b θ : ℝ} {I : Incoming g (d+1)} {N : StageData g d}
    (h : r.Stage b θ I N) : (withPeriod r a C₁).Stage b θ I N :=
  ⟨h.rules, h.inputs, h.step, h.allocation, h.strength, h.centres⟩

theorem system_period {cm : PassProfile (1/4) (1/2)} {b : ℝ} {x : ObservationMoveInput (d+1)}
    {T : TrialSystem x} (h : r.System cm b x T) : (withPeriod r a C₁).System cm b x T :=
  ⟨h.continuous, fun θ hθ => stage_period a C₁ (h.stage θ hθ), h.incoming⟩

theorem systemPair_period {P : PassConstants r.t.τ} {K : MoveConstants} {b : ℝ}
    {x x' : ObservationMoveInput (d+1)} {T : TrialSystem x} {T' : TrialSystem x'}
    (h : r.SystemPair P K b x x' T T') : (withPeriod r a C₁).SystemPair P K b x x' T T' where
  rules := by
    obtain ⟨D, hD⟩ := h.rules
    exact ⟨D, hD.range, hD.reference, hD.actual⟩
  actual := system_period a C₁ h.actual
  reference := system_period a C₁ h.reference
  energies := h.energies
  translations := h.translations

theorem systems_period {P : PassConstants r.t.τ} {K : MoveConstants} (h : r.Systems P K) :
    (withPeriod r a C₁).Systems P K := by
  obtain ⟨b₀, B₀, m, hb₀, hB₀, h⟩ := h
  refine ⟨b₀, B₀, m, hb₀, hB₀, fun g g' hp b hb hs k I I' κ hl S S' hc => ?_⟩
  obtain ⟨T, T', hT⟩ := h g g' (pair_period (r := withPeriod r a C₁) r.a r.C₁ hp) b hb hs
    k I I' κ (level_period (r := withPeriod r a C₁) r.a r.C₁ hl) S S'
    (centrePair_period (r := withPeriod r a C₁) r.a r.C₁ hc)
  exact ⟨T, T', systemPair_period a C₁ hT⟩

theorem first_period {R : ℕ} [NeZero R] {β : ℝ}
    {N : MarkedStage (Site R R) Empty (Site R R) (InitialLabel R) (d+1)} (h : r.First β N) :
    (withPeriod r a C₁).First β N :=
  ⟨h.rules, h.inputs, h.step, h.strength⟩

theorem firsts_period (h : r.Firsts) : (withPeriod r a C₁).Firsts := by
  obtain ⟨b₀, N₀, l₀, hb₀, h⟩ := h
  refine ⟨b₀, N₀, l₀, hb₀, fun β hβ R R' _ _ hR hR' => ?_⟩
  obtain ⟨N, N', hN⟩ := h β hβ R R' hR hR'
  exact ⟨N, N', first_period a C₁ hN.actual, first_period a C₁ hN.reference, hN.incoming,
    hN.symmetric, hN.matched⟩

theorem last_period {R : ℕ} [NeZero R] {b : ℝ} {U : Config (Site R R) (d+1) → ℝ}
    {N : MarkedStage (Site R R) Empty (Site R R) (Bond R) (d+1)} (h : r.Last b U N) :
    (withPeriod r a C₁).Last b U N :=
  ⟨h.rules, h.inputs, h.step, h.strength⟩

theorem ends_period (h : r.Ends) : (withPeriod r a C₁).Ends := by
  obtain ⟨b₀, B₀, m, hb₀, hB₀, h⟩ := h
  refine ⟨b₀, B₀, m, hb₀, hB₀, fun R R' _ _ hR hRR hm b hb hs k U K U' K' κ hl => ?_⟩
  obtain ⟨N, N', h1, h2, h3⟩ := h R R' hR hRR hm b hb hs k U K U' K' κ
    (level_period (r := withPeriod r a C₁) r.a r.C₁ hl)
  exact ⟨N, N', last_period a C₁ h1, last_period a C₁ h2, h3⟩

end
end SigmaModel.ClockSupply
