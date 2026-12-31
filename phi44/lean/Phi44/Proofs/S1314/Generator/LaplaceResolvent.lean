module

public import Phi44.Proofs.S1314.Generator.CoreDensity
public import Phi44.Proofs.S1314.Generator.LaplaceDynkin
import Phi44.Proofs.S1314.Generator.CriticalInclusion
import Phi44.Proofs.S1314.Generator.ResolventEstimates

/-! Identification of the Laplace pairing with the resolvent of the closed form. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace Phi44.Proofs.Generator

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : ℝ} {φ : ℝ → Ω → Field}

/-- Passing from cylinder resolvent sources to every (L^2) source. -/
public theorem critical_laplace_resolvent (hwalk : WalkBounds.Stmt) {B : ℝ}
    (hg : 0 < g) (hμ : CriticalLawWellDefined g) (hB₀ : 0 ≤ B)
    (hB : ∀ x : Site, eLpNorm (fun ψ : Field => ψ x) 2 (criticalLaw g) ≤ ENNReal.ofReal B)
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} (hφ : IsCriticalLangevin g ξ φ P)
    (hstat : IsStationaryProcess φ P)
    (F G : L2 (criticalLaw g)) (s : ℝ) (hs : 0 < s) (U : L2 (criticalLaw g))
    (hU : IsGradResolvent (criticalLaw g) s F U) :
    laplacePairing φ P s G F = ⟪G, U⟫_ℝ := by
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_criticalLaw
  let D : L2 μ := F + (1 - s) • U
  have hD : IsGradResolvent μ 1 D U := grad_resolvent_at_one hU
  let ε (n : ℕ) := (1 : ℝ) / (n + 1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose S f hf ha using fun n =>
    critical_generator_core_density hwalk hg hμ hB₀ hB D (ε n) (he n)
  choose X Y hX hY hXY using fun n =>
    critical_cylinder_inclusion hg hμ (S n) (f n) (hf n)
  let A (n : ℕ) : L2 μ := X n - Y n
  have hcoe (n : ℕ) :
      (fun x => A n x) =ᵐ[μ] fun x => f n x - cylinderGenerator g (S n) (f n) x :=
    (Lp.coeFn_sub (X n) (Y n)).trans ((hX n).sub (hY n))
  have hdist (n : ℕ) : dist (A n) D < ε n := by
    rw [dist_comm, ← ENNReal.ofReal_lt_ofReal_iff (he n), ← Lp.edist_dist, Lp.edist_def]
    rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub (hcoe n))]
    exact ha n
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAt : Tendsto A atTop (𝓝 D) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le) hεt
  have hXt : Tendsto X atTop (𝓝 U) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) ?_ hεt
    intro n
    have H := grad_resolvent_norm_bound (by norm_num : (0 : ℝ) < 1)
      (grad_resolvent_sub (hXY n) hD)
    rw [div_one] at H
    have hd : ‖A n - D‖ ≤ ε n := by simpa only [dist_eq_norm] using (hdist n).le
    rw [dist_eq_norm]
    exact H.trans hd
  let Q (n : ℕ) : L2 μ := s • X n - Y n
  have hQt : Tendsto Q atTop (𝓝 F) := by
    have heq (n : ℕ) : A n + (s - 1) • X n = Q n := by
      unfold A Q
      module
    have he' : D + (s - 1) • U = F := by
      unfold D
      module
    have H := hAt.add (hXt.const_smul (s - 1))
    rw [he'] at H
    exact H.congr heq
  have hLaw (t : ℝ) (ht : 0 ≤ t) : HasLaw (φ t) μ P := stationary_marginal hstat hφ.initial_law ht
  have hc : ∀ᵐ w ∂P, ContinuousOn (fun t => φ t w) (Ici 0) :=
    hφ.continuous.mono fun w h => continuousOn_pi.2 h
  have hLap := (laplace_pairing_continuous_final hLaw hc s hs G).continuousAt.tendsto.comp hQt
  have hInn := (continuous_const.inner continuous_id : Continuous fun u : L2 μ => ⟪G, u⟫_ℝ)
  have hLim := hInn.continuousAt.tendsto.comp hXt
  exact tendsto_nhds_unique_of_eventuallyEq hLap hLim
    (Eventually.of_forall fun n => cylinder_laplace_identity hwalk hg.le hμ hφ hstat (hf n)
      (X n) (Y n) (hX n) (hY n) s hs G)

end Phi44.Proofs.Generator
