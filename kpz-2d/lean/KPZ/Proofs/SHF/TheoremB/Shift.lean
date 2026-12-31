module

public import KPZ.Statements.SHF.Stationary

/-!
# The conclusions of Corollary 4.2 along a shifted subsequence

Proposition 5.3 (`MeasurementsConverge`) quantifies over stationary laws and torus noises at
**every** index `k`; they exist only once `ε_k ≤ L_k` (the paper: "Let `k` be so large that …",
`05-coupling.tex:87`). The conclusions of Corollary 4.2 hold along `φ ∘ (· + m)` whenever they
hold along `φ`, so Proposition 5.3 may be applied from the index `m` on.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremBProof

/-- Convergence in finite-dimensional law survives the shift of the index. -/
public theorem fddTendsto_shift {J : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {X : ∀ k, J → Ωk k → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : J → Ω' → ℝ} (h : FddTendsto Pk X P' Y) (m : ℕ) :
    FddTendsto (fun k => Pk (k + m)) (fun k => X (k + m)) P' Y := by
  intro n j
  have h' := h n j
  exact ⟨fun k => h'.forall_aemeasurable (k + m), h'.aemeasurable_limit,
    h'.tendsto.comp (tendsto_add_atTop_nat m)⟩

/-- The noise sequence from the index `m` on. -/
public def shiftNoise (N : NoiseSequence) (m : ℕ) : NoiseSequence where
  Ω k := N.Ω (k + m)
  m k := N.m (k + m)
  P k := N.P (k + m)
  prob k := N.prob (k + m)
  ξ k := N.ξ (k + m)
  white k := N.white (k + m)

public theorem isLimitAlong_shift {η : Mollifier} {ε v : ℕ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} (h : IsLimitAlong η ε v P Z)
    (m : ℕ) : IsLimitAlong η (fun k => ε (k + m)) (fun k => v (k + m)) P Z := by
  obtain ⟨N, hN⟩ := h
  exact ⟨shiftNoise N m, fddTendsto_shift hN m⟩

/-- **The conclusions of Corollary 4.2 along `φ ∘ (· + m)`.** -/
public theorem twoFutureConclusions_shift {η : Mollifier} {θ : ℝ}
    {S : TwoFutureSequence η (unitLength η θ)} {φ : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν1 ν2 : ℝ≥0 → Ω → Measure Plane} {Z1 Z2 : Flow Ω}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (h : TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ) (m : ℕ) :
    TwoFutureConclusions η θ S (fun k => φ (k + m)) P ν1 ν2 Z1 Z2 Ψ := by
  obtain ⟨⟨⟨hLP, hLA, hF⟩, hrest⟩, hTwo, hae, hF2⟩ := h
  exact ⟨⟨⟨hLP, isLimitAlong_shift hLA m, fddTendsto_shift hF m⟩, hrest⟩, hTwo, hae,
    fddTendsto_shift hF2 m⟩

end KPZ.SHF.TheoremBProof
