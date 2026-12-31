module

public import YMFlow.M1.Proofs.Marginal.Cond
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Marginal: the averaged conditional densities and their uniform convergence

`pint β Y ν u = ∫ Q(u, V) dν(V)`; for the images `ν_k` of Wilson's laws under the periodic extension
which converge weakly, the functions `pint β Y ν_k` converge uniformly to `pint β Y μ`: pointwise by
`InfVol.tendsto_integral_of_tendsto`, and they are equicontinuous because `Q` is uniformly continuous
(compactness of the fields).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M1.Marginal

open YMFlow YMFlow.Marginal YMFlow.InfVol

variable {N : ℕ}

/-- `u ↦ ∫ Q(u, V) dν(V)`. -/
def pint (N : ℕ) (β : ℝ) (Y : Finset (Link ℤ)) (ν : Measure (Field ℤ (SU N))) (u : ↥Y → SU N) : ℝ :=
  ∫ V, Q N β Y u V ∂ν

theorem integrable_Q (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (ν : Measure (Field ℤ (SU N)))
    [IsFiniteMeasure ν] : Integrable (fun V => Q N β Y u V) ν :=
  (continuous_Q_right β Y u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_pint (β : ℝ) (Y : Finset (Link ℤ)) (ν : Measure (Field ℤ (SU N)))
    [IsProbabilityMeasure ν] : Continuous (pint N β Y ν) := by
  have h2 : Continuous fun u : ↥Y → SU N => ∫ V in Set.univ, Q N β Y u V ∂ν :=
    continuous_parametric_integral_of_continuous (X := ↥Y → SU N) (Y := Field ℤ (SU N))
      (E := ℝ) (μ := ν) (f := fun u V => Q N β Y u V) (continuous_Q β Y) isCompact_univ
  rw [Measure.restrict_univ] at h2
  exact h2

theorem pint_bounds (β : ℝ) (Y : Finset (Link ℤ)) (ν : Measure (Field ℤ (SU N)))
    [IsProbabilityMeasure ν] (u : ↥Y → SU N) :
    Real.exp (-(2 * |β| * (plaqAround Y).card)) ≤ pint N β Y ν u ∧
      pint N β Y ν u ≤ Real.exp (2 * |β| * (plaqAround Y).card) := by
  constructor
  · have := integral_mono (integrable_const (Real.exp (-(2 * |β| * (plaqAround Y).card))))
      (integrable_Q β Y u ν) (fun V => le_Q β Y u V)
    simpa [pint] using this
  · have := integral_mono (integrable_Q β Y u ν)
      (integrable_const (Real.exp (2 * |β| * (plaqAround Y).card))) (fun V => Q_le β Y u V)
    simpa [pint] using this

theorem equicontinuous_pint (β : ℝ) (Y : Finset (Link ℤ)) {ι : Type*}
    (ν : ι → Measure (Field ℤ (SU N))) [∀ i, IsProbabilityMeasure (ν i)] :
    Equicontinuous fun i => pint N β Y (ν i) := by
  intro u₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [Q_equicont β Y u₀ (half_pos hε)] with u hu i
  rw [Real.dist_eq, abs_sub_comm]
  have h1 : pint N β Y (ν i) u - pint N β Y (ν i) u₀ =
      ∫ V, (Q N β Y u V - Q N β Y u₀ V) ∂ν i :=
    (integral_sub (integrable_Q β Y u _) (integrable_Q β Y u₀ _)).symm
  rw [h1]
  calc |∫ V, (Q N β Y u V - Q N β Y u₀ V) ∂ν i|
      ≤ ∫ V, |Q N β Y u V - Q N β Y u₀ V| ∂ν i := abs_integral_le_integral_abs
    _ ≤ ∫ _V, ε / 2 ∂ν i := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun V => (hu V).le)
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

theorem tendsto_integral_pw {β : ℝ} {μ : ProbabilityMeasure (Field ℤ (SU N))} {L : ℕ → ℕ+}
    (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ))
    {Ψ : Field ℤ (SU N) → ℝ} (hΨ : Continuous Ψ) :
    Tendsto (fun k => ∫ V, Ψ V ∂(periodicWilson N β (L k) : Measure (Field ℤ (SU N)))) atTop
      (𝓝 (∫ V, Ψ V ∂(μ : Measure (Field ℤ (SU N))))) := by
  have h := tendsto_integral_of_tendsto hconv hΨ
  refine h.congr fun k => ?_
  change _ = ∫ V, Ψ V ∂((wilsonLaw (L k) β).map fun U => periodic (L k) U)
  rw [integral_map (measurable_periodic (L k)).aemeasurable hΨ.aestronglyMeasurable]

theorem tendsto_pint {β : ℝ} {μ : ProbabilityMeasure (Field ℤ (SU N))} {L : ℕ → ℕ+}
    (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ)) (Y : Finset (Link ℤ))
    (u : ↥Y → SU N) :
    Tendsto (fun k => pint N β Y (periodicWilson N β (L k) : Measure (Field ℤ (SU N))) u) atTop
      (𝓝 (pint N β Y (μ : Measure (Field ℤ (SU N))) u)) :=
  tendsto_integral_pw hconv (continuous_Q_right β Y u)

theorem tendstoUniformly_pint {β : ℝ} {μ : ProbabilityMeasure (Field ℤ (SU N))} {L : ℕ → ℕ+}
    (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ)) (Y : Finset (Link ℤ)) :
    TendstoUniformly
      (fun k => pint N β Y (periodicWilson N β (L k) : Measure (Field ℤ (SU N))))
      (pint N β Y (μ : Measure (Field ℤ (SU N)))) atTop := by
  have heq := equicontinuous_pint β Y
    (fun k => (periodicWilson N β (L k) : Measure (Field ℤ (SU N))))
  have hpt : Tendsto (fun k => pint N β Y (periodicWilson N β (L k) : Measure (Field ℤ (SU N))))
      atTop (𝓝 (pint N β Y (μ : Measure (Field ℤ (SU N))))) :=
    tendsto_pi_nhds.2 fun u => tendsto_pint hconv Y u
  exact (UniformFun.tendsto_iff_tendstoUniformly).1 ((heq.tendsto_uniformFun_iff_pi _ _).2 hpt)

end YMFlow.M1.Marginal
