module

public import Phi44.Statements.S1314.Generator
public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.P1.MobLim.Laplace

/-!
# Resolvent pairing and physical spin correlations

The comparison at paper lines 5036–5039 uses the critical law at the times
where an L² representative is evaluated.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Phi44.Proofs.MobLim

private theorem spin_ae_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Field} {X : Ω → Field} (hX : HasLaw X μ P)
    {F : L2 μ} {x : Site} (hF : (F : Field → ℝ) =ᵐ[μ] fun ψ => ψ x) :
    ∀ᵐ w ∂P, F (X w) = X w x :=
  (hX.ae_iff ((Lp.stronglyMeasurable F).measurable.eq (measurable_pi_apply x))).2 hF

/-- Substitution of the physical spins for their L² representatives in the
time pairing, when the two time marginals have the reference law. -/
public theorem timePairing_spin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Field} {φ : ℝ → Ω → Field} {t : ℝ} {x : Site}
    (h0 : HasLaw (φ 0) μ P) (ht : HasLaw (φ t) μ P) {F G : L2 μ}
    (hF : (F : Field → ℝ) =ᵐ[μ] fun ψ => ψ x)
    (hG : (G : Field → ℝ) =ᵐ[μ] fun ψ => ψ 0) :
    timePairing φ P G F t = dynCorrelation φ P t x := by
  apply integral_congr_ae
  filter_upwards [spin_ae_comp h0 hG, spin_ae_comp ht hF] with w h₁ h₂
  rw [h₁, h₂]

/-- At equilibrium, the Laplace coefficient of the physical kernel equals the
static covariance coefficient minus the shifted generator resolvent pairing. -/
public theorem laplaceKernel_eq_resolvent_pairing {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure Field} {φ : ℝ → Ω → Field}
    {F G U : L2 μ} {x : Site} {s : ℝ} (hs : 0 < s)
    (hF : (F : Field → ℝ) =ᵐ[μ] fun ψ => ψ x)
    (hG : (G : Field → ℝ) =ᵐ[μ] fun ψ => ψ 0)
    (hMarginal : ∀ t ≥ 0, HasLaw (φ t) μ P)
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt (fun r => dynCorrelation φ P r x)
      (-dynKernel φ P t x) (Ici 0) t)
    (hkernel : ∀ t ≥ 0, ‖dynKernel φ P t x‖ ≤ 1)
    (hint : IntegrableOn (fun t => Real.exp (-s * t) * timePairing φ P G F t) (Ioi 0))
    (hresolve : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * timePairing φ P G F t) = ⟪G, U⟫_ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * dynKernel φ P t x) =
      ⟪G, F⟫_ℝ - s * ⟪G, U⟫_ℝ := by
  have he : (fun t => Real.exp (-s * t) * timePairing φ P G F t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => Real.exp (-s * t) * dynCorrelation φ P t x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    rw [timePairing_spin (hMarginal 0 le_rfl) (hMarginal t (show 0 < t from ht).le) hF hG]
  have hcov : dynCorrelation φ P 0 x = ⟪G, F⟫_ℝ := by
    rw [← timePairing_spin (hMarginal 0 le_rfl) (hMarginal 0 le_rfl) hF hG, timePairing,
      MeasureTheory.L2.inner_def]
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm, Function.comp_apply, Pi.mul_apply] using
      (hMarginal 0 le_rfl).integral_comp ((Lp.stronglyMeasurable G).mul
        (Lp.stronglyMeasurable F)).aestronglyMeasurable
  rw [(laplace_neg_derivative hs hderiv hkernel (hint.congr he)).2, hcov,
    ← integral_congr_ae he, hresolve]

end Phi44.Proofs.MobLim
