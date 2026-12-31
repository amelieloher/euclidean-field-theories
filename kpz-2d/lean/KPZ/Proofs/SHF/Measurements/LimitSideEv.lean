module

public import KPZ.Proofs.SHF.Measurements.LimitSide

/-!
# The limit side of Proposition 5.3, with positivity for large `k` only

Source: `paper-shf/sections/05-coupling.tex:86-91` (Steps 1-2 of the proof of Proposition 5.3,
`p.meas`; "Let `k` be so large that `ε_k ≤ R` and `L_k ≥ 8R`").

`KPZ.SHF.MeasurementsProof.limit_side` assumes the prelimit heat masses a.s. positive for every
`k`. For the first indices the side `L_k` may be `≤ 0` (only `L_k → ∞` is assumed), and then no
positivity is available. `limit_side_ev` assumes it for large `k`: the conclusions of
Corollary 4.2 pass to the tail `k ↦ φ (k + K)` of the subsequence (`twoFutureConclusions_shift`),
`limit_side` applies there, and its limits along the tail are the limits along `φ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF.MeasurementsProof

/-- Convergence in finite-dimensional law passes to the tails of the sequence. -/
theorem fddTendsto_shift {J : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {X : ∀ k, J → Ωk k → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : J → Ω → ℝ}
    (h : FddTendsto Pk X P Y) (K : ℕ) :
    FddTendsto (fun k => Pk (k + K)) (fun k => X (k + K)) P Y := fun n j =>
  ⟨fun i => (h n j).forall_aemeasurable (i + K), (h n j).aemeasurable_limit,
    (h n j).tendsto.comp (tendsto_add_atTop_nat K)⟩

/-- A limit along `(ε_k, v_k)` is a limit along every tail. -/
theorem isLimitAlong_shift {η : Mollifier} {ε v : ℕ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} (h : IsLimitAlong η ε v P Z)
    (K : ℕ) : IsLimitAlong η (fun k => ε (k + K)) (fun k => v (k + K)) P Z := by
  obtain ⟨N, hN⟩ := h
  exact ⟨⟨fun k => N.Ω (k + K), fun k => N.m (k + K), fun k => N.P (k + K),
    fun k => N.prob (k + K), fun k => N.ξ (k + K), fun k => N.white (k + K)⟩,
    fddTendsto_shift hN K⟩

variable {η : Mollifier} {θ : ℝ} {S : TwoFutureSequence η (unitLength η θ)} {φ : ℕ → ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν1 ν2 : ℝ≥0 → Ω → Measure Plane} {Z1 Z2 : Flow Ω}
  {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}

/-- The conclusions of Corollary 4.2 hold along every tail of the subsequence. -/
theorem twoFutureConclusions_shift (hC : TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ)
    (K : ℕ) : TwoFutureConclusions η θ S (fun k => φ (k + K)) P ν1 ν2 Z1 Z2 Ψ := by
  obtain ⟨⟨⟨hlp, hla, hfdd⟩, h2⟩, h3, h4, h5⟩ := hC
  exact ⟨⟨⟨hlp, isLimitAlong_shift hla K, fddTendsto_shift hfdd K⟩, h2⟩, h3, h4,
    fddTendsto_shift h5 K⟩

/-- **The limit side of Proposition 5.3** (Steps 1-2 for the limit objects, and the convergence of
the means), as `limit_side`, with the prelimit heat masses a.s. positive only for large `k`. -/
theorem limit_side_ev (hC : TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ)
    (hpos : ∀ᶠ k in atTop, ∀ t (b : ℝ) y, 0 < b →
      (∀ᵐ ω ∂S.P (φ k), 0 < (heatMass b (S.measure (φ k) t ω) y).toReal) ∧
      ∀ᵐ ω ∂S.P (φ k),
        0 < (heatMass b (heightMeasure (S.H2 (φ k)) (unitLength η θ) t ω) y).toReal)
    (hmom1 : ∀ t (b : ℝ) y, 0 < b → ∃ M : ℝ, ∀ᶠ k in atTop,
      ∫⁻ ω, ‖measureHeight b (S.measure (φ k) t ω) y‖ₑ ^ 4 ∂S.P (φ k) ≤ ENNReal.ofReal M)
    (hmom2 : ∀ t (b : ℝ) y, 0 < b → ∃ M : ℝ, ∀ᶠ k in atTop,
      ∫⁻ ω, ‖measureHeight b (heightMeasure (S.H2 (φ k)) (unitLength η θ) t ω) y‖ₑ ^ 4
        ∂S.P (φ k) ≤ ENNReal.ofReal M)
    {R : ℝ} (hR : 0 < R) :
    let T := (R ^ 2).toNNReal
    let X : Plane → Ω → ℝ := fun y ω => measureHeight (R ^ 2) (ν1 T ω) y
    (limitSpreadENN P (ν1 0) R < ⊤ ∧
      limitSpread P (ν1 0) R = 1 + (∫ ω, (measureHeight (2 * R ^ 2) (ν1 0 ω) 0 -
        measureHeight (R ^ 2) (ν1 0 ω) 0) ∂P) / Real.log 2 ∧
      Tendsto (fun k => ∫ ω, (measureHeight (2 * R ^ 2) (S.measure (φ k) 0 ω) 0 -
        measureHeight (R ^ 2) (S.measure (φ k) 0 ω) 0) ∂S.P (φ k)) atTop
        (𝓝 (∫ ω, (measureHeight (2 * R ^ 2) (ν1 0 ω) 0 - measureHeight (R ^ 2) (ν1 0 ω) 0) ∂P))) ∧
    ∀ y : Plane, MemLp (X y) 2 P ∧ Integrable (fun ω => X 0 ω * X y ω) P ∧
      futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y =
        ∫ ω, (X 0 ω - (P[X 0 | measureSigma (ν1 0)]) ω) *
          (X y ω - (P[X y | measureSigma (ν1 0)]) ω) ∂P ∧
      Tendsto (fun k => ∫ ω, (1 / 2 : ℝ) *
        ((measureHeight (R ^ 2) (S.measure (φ k) T ω) 0 -
            measureHeight (R ^ 2) (heightMeasure (S.H2 (φ k)) (unitLength η θ) T ω) 0) *
          (measureHeight (R ^ 2) (S.measure (φ k) T ω) y -
            measureHeight (R ^ 2) (heightMeasure (S.H2 (φ k)) (unitLength η θ) T ω) y))
          ∂S.P (φ k)) atTop (𝓝 (futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y)) := by
  intro T X
  obtain ⟨K, hK⟩ := eventually_atTop.1 hpos
  have hs := tendsto_add_atTop_nat K
  have h := limit_side (φ := fun k => φ (k + K)) (twoFutureConclusions_shift hC K)
    (fun k t b y hb => (hK (k + K) (Nat.le_add_left K k) t b y hb).1)
    (fun k t b y hb => (hK (k + K) (Nat.le_add_left K k) t b y hb).2)
    (fun t b y hb => by
      obtain ⟨M, hM⟩ := hmom1 t b y hb
      exact ⟨M, hs.eventually hM⟩)
    (fun t b y hb => by
      obtain ⟨M, hM⟩ := hmom2 t b y hb
      exact ⟨M, hs.eventually hM⟩) hR
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨h1, h2, (tendsto_add_atTop_iff_nat K).1 h3⟩, fun y => ?_⟩
  obtain ⟨h5, h6, h7, h8⟩ := h4 y
  exact ⟨h5, h6, h7, (tendsto_add_atTop_iff_nat K).1 h8⟩

end KPZ.SHF.MeasurementsProof
