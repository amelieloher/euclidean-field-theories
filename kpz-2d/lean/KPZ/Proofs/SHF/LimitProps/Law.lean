module

public import KPZ.Defs.SHF.LimitPoint
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Finite-dimensional limits in law: reindexing, uniqueness, bounded continuous tests

Tools for the properties of limit points (`KPZ.SHF.LimitMean.Stmt`,
`KPZ.SHF.LimitIndependence.Stmt`, `KPZ.SHF.LimitInvariance.Stmt`):

* `fddTendsto_comp`: a reindexed family converges in finite-dimensional law;
* `sameFddLaw_of_fddTendsto`: two sequences of families with the same finite-dimensional laws
  have limits with the same finite-dimensional laws;
* `tendsto_integral_of_fddTendsto`: the means of a bounded continuous function of finitely many
  coordinates converge.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

namespace KPZ.SHF.LimitProps

variable {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- A reindexed family converges in finite-dimensional law. -/
public theorem fddTendsto_comp {X : ∀ k, J → Ω k → ℝ} {Y : J → Ω' → ℝ}
    (h : FddTendsto P X P' Y) {J' : Type*} (T : J' → J) :
    FddTendsto P (fun k j ω => X k (T j) ω) P' (fun j ω => Y (T j) ω) :=
  fun n j => h n (T ∘ j)

/-- **Uniqueness of the limit in law.** If `X k` and `X' k` have the same finite-dimensional laws
for every `k`, and they converge to `Y` and `Y'`, then `Y` and `Y'` have the same
finite-dimensional laws. -/
public theorem sameFddLaw_of_fddTendsto {X X' : ∀ k, J → Ω k → ℝ} {Y Y' : J → Ω' → ℝ}
    (h : FddTendsto P X P' Y) (h' : FddTendsto P X' P' Y')
    (hk : ∀ k, SameFddLaw (P k) (X k) (P k) (X' k)) : SameFddLaw P' Y P' Y' := by
  intro n j
  have h₁ := h n j
  have h₂ := h' n j
  have h₃ : TendstoInDistribution (fun k ω i => X k (j i) ω) atTop (fun ω i => Y' (j i) ω) P P' :=
    { forall_aemeasurable := h₁.forall_aemeasurable
      aemeasurable_limit := h₂.aemeasurable_limit
      tendsto := by
        have e : (fun k => (⟨(P k).map (fun ω i => X k (j i) ω), inferInstance⟩ :
            ProbabilityMeasure (Fin n → ℝ))) =
            fun k => ⟨(P k).map (fun ω i => X' k (j i) ω), inferInstance⟩ := by
          funext k
          exact Subtype.ext (hk k n j)
        rw [e]
        exact h₂.tendsto }
  exact tendstoInDistribution_unique _ h₁ h₃

/-- **Bounded continuous tests.** If `X → Y` in finite-dimensional law, the means of a bounded
continuous function of finitely many coordinates converge. -/
public theorem tendsto_integral_of_fddTendsto {X : ∀ k, J → Ω k → ℝ} {Y : J → Ω' → ℝ}
    (h : FddTendsto P X P' Y) {n : ℕ} (j : Fin n → J) (F : (Fin n → ℝ) →ᵇ ℝ) :
    Tendsto (fun k => ∫ ω, F (fun i => X k (j i) ω) ∂P k) atTop
      (𝓝 (∫ ω, F (fun i => Y (j i) ω) ∂P')) :=
  (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (h n j).forall_aemeasurable
    (h n j).aemeasurable_limit).1 (h n j) F

/-- The coordinates of the limit are almost everywhere measurable. -/
public theorem aemeasurable_of_fddTendsto {X : ∀ k, J → Ω k → ℝ} {Y : J → Ω' → ℝ}
    (h : FddTendsto P X P' Y) (q : J) : AEMeasurable (Y q) P' := by
  have h₁ := (h 1 fun _ => q).aemeasurable_limit
  exact (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable h₁

/-- The coordinates of the prelimit families are almost everywhere measurable. -/
public theorem aemeasurable_of_fddTendsto' {X : ∀ k, J → Ω k → ℝ} {Y : J → Ω' → ℝ}
    (h : FddTendsto P X P' Y) (k : ℕ) (q : J) : AEMeasurable (X k q) (P k) := by
  have h₁ := (h 1 fun _ => q).forall_aemeasurable k
  exact (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable h₁

end KPZ.SHF.LimitProps
