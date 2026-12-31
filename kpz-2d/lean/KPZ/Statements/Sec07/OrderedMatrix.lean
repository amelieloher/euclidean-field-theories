module

public import KPZ.Defs.Measurements
public import Mathlib.MeasureTheory.Function.L2Space

/-! The ordered increment matrix and its exact multiplication and change of units. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ

/-- The state space of the ordered matrix (7.7), Section 7.5. -/
abbrev OrderedMatrixSpace (μ : Measure Height) := ℝ × Lp ℝ 2 μ × ℝ

/-- The matrix T_g of (7.7) (Section 7.5). -/
def incrementTranslation {μ : Measure Height} (g : Lp ℝ 2 μ)
    (z : OrderedMatrixSpace μ) : OrderedMatrixSpace μ :=
  (z.1 + ⟪g, z.2.1⟫_ℝ + (‖g‖ ^ 2 / 2) * z.2.2, z.2.1 + z.2.2 • g, z.2.2)

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The matrix U_t(Θ) of (7.7) (Section 7.5), as an action.
The two endpoint predictions and transition operator are characterised by their L²
pairings against every test. These are exactly the conditional expectations and
semigroup of the paper. All representatives are evaluated only at points with law μ. -/
def IsOrderedIncrementMatrix (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (Θ : Height → ℝ) (t : ℝ)
    (U : OrderedMatrixSpace μ →
      OrderedMatrixSpace μ) : Prop :=
  let H := fun z : Height × Ω => flow η d v ξ 0 t z.1 z.2
  let I := fun z : Height × Ω => Θ (H z) - Θ z.1
  MemLp I 2 (μ.prod P) ∧
  ∃ (bMinus bPlus : Lp ℝ 2 μ) (Q : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
    (∀ g : Lp ℝ 2 μ,
      ⟪g, bMinus⟫_ℝ = ∫ z : Height × Ω, g z.1 * I z ∂μ.prod P) ∧
    (∀ g : Lp ℝ 2 μ,
      ⟪bPlus, g⟫_ℝ = ∫ z : Height × Ω, I z * g (center l (H z)) ∂μ.prod P) ∧
    (∀ f g : Lp ℝ 2 μ, ⟪f, Q g⟫_ℝ =
      ∫ z : Height × Ω, f z.1 * g (center l (H z)) ∂μ.prod P) ∧
    ∀ z, U z = (z.1 + ⟪bPlus, z.2.1⟫_ℝ + (∫ x, I x ^ 2 ∂μ.prod P) / 2 * z.2.2,
      Q z.2.1 + z.2.2 • bMinus, z.2.2)

/-- The change of length units h(x) ↦ h(ax) (the proof of Proposition 7.6). -/
def rescaleHeight (a : ℝ) (h : Height) : Height :=
  ⟨fun x => h (a • x), h.continuous.comp (continuous_id.const_smul a)⟩

/-- Proposition 7.6, An exact identity for the change of radius.
The ordered increment matrices multiply under time addition and are conjugated by
T_g under adding the centred field test g. The change of units is the conjugation
at time a²t by the difference of the smoothing values. We identify the fields
by pulling the new observable back to the old height space, as in the proof of Proposition 7.6.
The scaled action is also identified on the new torus by transporting L² classes.
Existence of the ordered actions is explicit. The square integrability and
translation property of Θ are the standing hypotheses in Section 7.5. -/
def OrderedIncrementMatrixIdentities.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ v : ℝ, 0 < v →
          ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      (∀ Θ : Height → ℝ, Measurable Θ →
        (∀ H : Height, IsPeriodic l H → ∀ c : ℝ, Θ (H + ContinuousMap.const Plane c) = Θ H + c) →
        (∀ t : ℝ, 0 ≤ t → MemLp
          (fun z : Height × Ω => Θ (flow η d v ξ 0 t z.1 z.2) - Θ z.1) 2 (μ.prod P)) →
        ∃ U : ℝ → OrderedMatrixSpace μ → OrderedMatrixSpace μ,
          (∀ t : ℝ, 0 ≤ t → IsOrderedIncrementMatrix η d v μ P ξ Θ t (U t)) ∧
          (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → U (s+t) = U s ∘ U t) ∧
          ∀ g : Lp ℝ 2 μ, ∀ t : ℝ, 0 ≤ t →
            IsOrderedIncrementMatrix η d v μ P ξ (fun h => Θ h + g (center l h)) t
              (incrementTranslation (-g) ∘ U t ∘ incrementTranslation g)) ∧
      ∀ a : ℝ, 1 ≤ a → a ≤ l.toReal → ∀ t : ℝ, 0 ≤ t →
        let l' := ENNReal.ofReal (l.toReal / a)
        ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (ξ' : NoiseSpace l' → Ω' → ℝ), IsRegularWhiteNoise l' ξ' P' →
        ∀ μ' : Measure Height, IsStationaryLaw η (d/a) v l' μ' →
        ∃ (g : Lp ℝ 2 μ) (U : OrderedMatrixSpace μ → OrderedMatrixSpace μ),
          (fun h : Height => g h) =ᵐ[μ]
            (fun h => smoothedHeight (a^2) h 0 - smoothedHeight 1 h 0) ∧
          IsOrderedIncrementMatrix η d v μ P ξ (fun h => smoothedHeight 1 h 0) (a^2*t) U ∧
          IsOrderedIncrementMatrix η d v μ P ξ (fun h => smoothedHeight 1 (rescaleHeight a h) 0)
            (a^2*t) (incrementTranslation (-g) ∘ U ∘ incrementTranslation g) ∧
          ∃ transport : Lp ℝ 2 μ' ≃ₗ[ℝ] Lp ℝ 2 μ,
            (∀ f : Lp ℝ 2 μ', (fun h : Height => transport f h) =ᵐ[μ]
              (fun h => f (rescaleHeight a h))) ∧
            let embed := fun z : OrderedMatrixSpace μ' => (z.1, transport z.2.1, z.2.2)
            let pull := fun z : OrderedMatrixSpace μ => (z.1, transport.symm z.2.1, z.2.2)
            IsOrderedIncrementMatrix η (d/a) v μ' P' ξ' (fun h => smoothedHeight 1 h 0) t
              (pull ∘ incrementTranslation (-g) ∘ U ∘ incrementTranslation g ∘ embed)

end KPZ
