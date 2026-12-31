module

public import Phi44.Proofs.P1.MobLim.Pairing

/-!
# Stationary spin correlations and the generator resolvent

The one-time laws from Lemma 13.1 (paper line 4465) justify identifying
the generator pairing with the physical spin correlation at line 5036.
-/

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Phi44.Proofs.MobLim

private theorem stationary_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Field} {φ : ℝ → Ω → Field} (hstat : IsStationaryProcess φ P)
    (h0 : HasLaw (φ 0) μ P) {t : ℝ} (ht : 0 ≤ t) : HasLaw (φ t) μ P := by
  refine ⟨hstat.1 t ht, ?_⟩
  have he := hstat.2 t ht 1 (fun _ => 0) (fun _ => le_rfl)
  simp only [zero_add] at he
  have hm (r : ℝ) (hr : 0 ≤ r) :
      AEMeasurable (fun w (_ : Fin 1) => φ r w) P :=
    AEMeasurable.of_eval fun _ => hstat.1 r hr
  have hm' := congrArg (Measure.map (fun f : Fin 1 → Field => f 0)) he
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable (hm t ht),
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable (hm 0 le_rfl)] at hm'
  exact hm'.trans h0.map_eq

/-- At every site, the physical Laplace kernel is the static spin covariance
minus the shifted generator resolvent pairing. The spin representatives can
be chosen arbitrarily in their L² classes. -/
public theorem critical_laplaceKernel_eq_resolvent_pairing
    {g : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}
    (hφ : IsCriticalLangevin g ξ φ P) (hstat : IsStationaryProcess φ P)
    {F G U : L2 (criticalLaw g)} {x : Site} {s : ℝ} (hs : 0 < s)
    (hF : (F : Field → ℝ) =ᵐ[criticalLaw g] fun ψ => ψ x)
    (hG : (G : Field → ℝ) =ᵐ[criticalLaw g] fun ψ => ψ 0)
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt (fun r => dynCorrelation φ P r x)
      (-dynKernel φ P t x) (Ici 0) t)
    (hkernel : ∀ t ≥ 0, ‖dynKernel φ P t x‖ ≤ 1)
    (hint : IntegrableOn (fun t => Real.exp (-s * t) * timePairing φ P G F t) (Ioi 0))
    (hresolve : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * timePairing φ P G F t) = ⟪G, U⟫_ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * dynKernel φ P t x) =
      ⟪G, F⟫_ℝ - s * ⟪G, U⟫_ℝ :=
  laplaceKernel_eq_resolvent_pairing hs hF hG
    (fun _ ht => stationary_hasLaw hstat hφ.initial_law ht) hderiv hkernel hint hresolve

end Phi44.Proofs.MobLim
