module

public import Phi44.Proofs.P1.MobLim.ResolventResponse
public import Phi44.Proofs.P1.MobLim.StationaryPairing
import Phi44.Proofs.P1.MobLim.Form
import Phi44.Proofs.P1.MobLim.Spin

/-!
# The critical Laplace kernel as a gradient resolvent response

This is the lattice coefficient identity at paper lines 5036–5039.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace Phi44.Proofs.MobLim

/-- A square-integrable coordinate in the closed spin span. -/
public noncomputable def spinInSpan {μ : Measure Field} {x : Site}
    (hx : MemLp (fun ψ : Field => ψ x) 2 μ) : spinSpan μ :=
  ⟨hx.toLp _, (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨x, hx.coeFn_toLp⟩)⟩

/-- The representative of a coordinate in the closed spin span. -/
public theorem spinInSpan_val {μ : Measure Field} {x : Site}
    (hx : MemLp (fun ψ : Field => ψ x) 2 μ) :
    (spinInSpan hx : L2 μ) = hx.toLp _ := by rfl

/-- Each spin has the corresponding lattice point mass as gradient. -/
public theorem gradient_of_spin {μ : Measure Field} [IsProbabilityMeasure μ] {C : ℝ}
    (hc : GradientClosable μ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 μ) (x : Site) :
    spinGradient hc hC hspin (spinInSpan (hspin x)) = lp.single 2 x 1 := by
  have ht := (gradGraph μ).sub_mem (spinGradient_graph hc hC hspin (spinInSpan (hspin x)))
    (spin_mem_gradGraph x (hspin x))
  change ((hspin x).toLp _ - (hspin x).toLp _, _) ∈ gradGraph μ at ht
  rw [sub_self] at ht
  have he := sub_eq_zero.mp (hc _ ht)
  simpa only [meanGrad_const] using congrArg (meanGrad μ) he

private theorem gradResolvent_pairing_symm {μ : Measure Field} {s : ℝ}
    {F G U V : L2 μ} (hU : IsGradResolvent μ s F U) (hV : IsGradResolvent μ s G V) :
    ⟪F, V⟫_ℝ = ⟪G, U⟫_ℝ := by
  obtain ⟨a, ha, hU⟩ := hU
  obtain ⟨b, hb, hV⟩ := hV
  rw [real_inner_comm V F, real_inner_comm U G, ← hU V b hb, ← hV U a ha,
    real_inner_comm a b, real_inner_comm U V]

/-- The Laplace coefficients form an ℓ² vector. Applying the identity plus
the slow compression to that vector gives the deterministic gradient of
the spin projection of the resolvent of the origin spin. -/
public theorem critical_laplaceKernel_spinResponse
    {g : ℝ} [IsProbabilityMeasure (criticalLaw g)] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}
    {C s : ℝ} (hs : 0 < s) (hφ : IsCriticalLangevin g ξ φ P)
    (hstat : IsStationaryProcess φ P)
    (hc : GradientClosable (criticalLaw g))
    (hC : ∀ F V, (F, V) ∈ gradGraph (criticalLaw g) → ‖meanGrad (criticalLaw g) V‖ ≤ C * ‖F‖)
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 (criticalLaw g))
    (hderiv : ∀ t ≥ 0, ∀ x : Site, HasDerivWithinAt (fun r => dynCorrelation φ P r x)
      (-dynKernel φ P t x) (Ici 0) t)
    (hkernel : ∀ t ≥ 0, (∀ x : Site, 0 ≤ dynKernel φ P t x) ∧
      Summable (dynKernel φ P t) ∧ ∑' x, dynKernel φ P t x ≤ 1)
    (hex : criticalGeneratorResolventExistsUnique g)
    (hres : ∀ (F G : L2 (criticalLaw g)) (U : L2 (criticalLaw g)),
      IsGradResolvent (criticalLaw g) s F U →
      IntegrableOn (fun t => Real.exp (-s * t) * timePairing φ P G F t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * timePairing φ P G F t = ⟪G, U⟫_ℝ) :
    ∃ (U : L2 (criticalLaw g)) (k : Ell2),
      IsGradResolvent (criticalLaw g) s ((hspin 0).toLp _) U ∧
      (∀ x : Site, k x = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * dynKernel φ P t x) ∧
      spinEnergyResponse hs hC k = spinGradient hc hC hspin
        ((spinSpan (criticalLaw g)).toSubmodule.orthogonalProjectionOnto U) ∧
      (∀ G : spinSpan (criticalLaw g), ⟪spinGradient hc hC hspin G, k⟫_ℝ =
        ⟪(G : L2 (criticalLaw g)), ((hspin 0).toLp _ : L2 (criticalLaw g))⟫_ℝ -
          s * ⟪(G : L2 (criticalLaw g)), U⟫_ℝ) := by
  obtain ⟨U, hU, _⟩ := hex ((hspin 0).toLp _) s hs
  obtain ⟨k, hk, hpair⟩ := gradResolvent_spinResponse hs hc hC hspin (spinInSpan (hspin 0)) hU
  refine ⟨U, k, hU, fun x => ?_, hk, hpair⟩
  have ht := hpair (spinInSpan (hspin x))
  rw [gradient_of_spin hc hC hspin x, lp.inner_single_left] at ht
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at ht
  obtain ⟨Ux, hUx, _⟩ := hex ((hspin x).toLp _) s hs
  obtain ⟨hi, hr⟩ := hres ((hspin x).toLp _) ((hspin 0).toLp _) Ux hUx
  have hb (t : ℝ) (ht' : 0 ≤ t) : ‖dynKernel φ P t x‖ ≤ 1 := by
    obtain ⟨hn, hs', hsum⟩ := hkernel t ht'
    rw [Real.norm_of_nonneg (hn x)]
    exact (hs'.le_tsum x fun y _ => hn y).trans hsum
  have hLap := critical_laplaceKernel_eq_resolvent_pairing hφ hstat hs
    (hspin x).coeFn_toLp (hspin 0).coeFn_toLp (fun t ht' => hderiv t ht' x) hb hi hr
  rw [gradResolvent_pairing_symm hU hUx, real_inner_comm ((hspin x).toLp _) ((hspin 0).toLp _)] at hLap
  exact ht.trans hLap.symm

end Phi44.Proofs.MobLim
