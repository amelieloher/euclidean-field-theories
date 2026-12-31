module

public import Phi44.Statements.Foundations.P1b.Gradient
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.S1011.FreeState
import Phi44.Proofs.P1.Grad.Core
import Phi44.Proofs.P1.Grad.Moments
import Phi44.Proofs.P1.Grad.Mean
import Phi44.Proofs.P1.Grad.Spin
import Phi44.Proofs.P1.Grad.Projection
import Phi44.Proofs.P1.Grad.Resolvent
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The critical-field gradient and its slow form (paper lines 245–251 and 5017–5019). -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Phi44.Proofs

private theorem gradient_closable {g mass : ℝ} {μ : Measure Field}
    (hGibbs : IsGibbs g mass 0 μ) (hfree : IsFreeState g mass μ)
    (hprob : ∀ (x : Site) η, IsProbabilityMeasure (specification g mass 0 {x} η)) :
    GradientClosable μ := by
  let : IsProbabilityMeasure μ := hGibbs.1
  intro V hV
  have hc (x : Site) : (fun φ => (V φ : Site → ℝ) x) =ᵐ[μ] 0 := by
    let ev : Ell2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : Site => ℝ) 2 x
    let w : L2 μ := ev.compLpL 2 μ V
    have hw : w =ᵐ[μ] fun φ => (V φ : Site → ℝ) x := ev.coeFn_compLpL V
    let l := innerSL ℝ w
    have hzero (u : L2 μ) (hu : u ∈ Grad.smoothClasses μ) : l u = 0 := by
      obtain ⟨G, hG, hu⟩ := hu
      obtain ⟨hmG, hmD, hdG⟩ := Grad.fibre_derivative G hG x
      obtain ⟨⟨B, hB⟩, D, hD⟩ := Grad.cylinder_bounds G hG x
      have hGlp := (Lp.memLp u).ae_eq hu
      have hDlp : MemLp (spinPartial G x) 2 μ :=
        MemLp.of_bound hmD.aestronglyMeasurable D (Filter.Eventually.of_forall hD)
      have hforce := Grad.singletonForce_memLp hfree 0 x
      have hmforce := (Grad.singletonForce_continuous g mass 0 x).measurable
      have hQ : MemLp (fun φ => G φ * Grad.singletonForce g mass 0 x φ) 2 μ := by
        apply hforce.of_le_mul (c := B) (hmG.mul hmforce).aestronglyMeasurable
        exact Filter.Eventually.of_forall fun φ => by
          rw [Pi.mul_apply, norm_mul]
          exact mul_le_mul_of_nonneg_right (hB φ) (norm_nonneg _)
      have ha := Grad.graph_adjoint hGibbs x (hprob x) hmforce G (spinPartial G x)
        hmG hmD hdG hGlp hDlp hQ 0 V hV
      have hr : (∫ φ, (0 : L2 μ) φ *
          (G φ * Grad.singletonForce g mass 0 x φ - spinPartial G x φ) ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with φ hφ
        rw [hφ, Pi.zero_apply, zero_mul]
      change ⟪w, u⟫_ℝ = 0
      rw [L2.inner_def, ← hr, ← ha]
      apply integral_congr_ae
      filter_upwards [hw, hu] with φ hφ hψ
      rw [hφ, hψ, RCLike.inner_apply', RCLike.conj_to_real]
    have hz : Submodule.span ℝ (Grad.smoothClasses μ) ≤ l.ker := Submodule.span_le.mpr hzero
    have hm : w ∈ closure (l.ker : Set (L2 μ)) :=
      closure_mono hz (Grad.smooth_span_dense μ w)
    have hww : l w = 0 := by
      rwa [l.isClosed_ker.closure_eq] at hm
    have hnorm : ‖w‖ ^ 2 = 0 := (real_inner_self_eq_norm_sq w).symm.trans hww
    have hwzero : ‖w‖ = 0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hnorm)
    have hwe : w = 0 := norm_eq_zero.mp hwzero
    exact hw.symm.trans (hwe ▸ Lp.coeFn_zero ℝ 2 μ)
  apply Lp.ext
  have hv : (V : Field → Ell2) =ᵐ[μ] 0 := (ae_all_iff.mpr hc).mono fun φ hφ => by
    ext x
    exact hφ x
  exact hv.trans (Lp.coeFn_zero (E := Ell2) (p := 2) (μ := μ)).symm

/-- The critical Gibbs gradient has a single-valued graph closure. -/
public theorem criticalGradientClosable_of (h1 : CriticalPoint.Stmt) (_h2 : GibbsMoments.Stmt)
    (_h3 : FreeStateLaw.Stmt) : CriticalGradientClosable.Stmt := by
  obtain ⟨g₀, hg₀, _, _, _, _, h⟩ := h1
  refine ⟨g₀, hg₀, fun g hg => ?_⟩
  have H := h g hg.1 hg.2.le
  exact gradient_closable H.2.2.2.2.2.2.2.1.1 (H.2.1 (criticalMass g))
    (fun x η => H.1 (criticalMass g) 0 {x} η)

/-- The critical slow form is densely defined and has a resolvent at each positive shift. -/
public theorem criticalSlowForm_of (h1 : CriticalPoint.Stmt) (_h2 : GibbsMoments.Stmt)
    (_h3 : FreeStateLaw.Stmt) (h4 : CriticalGradientClosable.Stmt) : CriticalSlowForm.Stmt := by
  obtain ⟨g₁, hg₁, _, _, _, _, h⟩ := h1
  obtain ⟨g₂, hg₂, hclose⟩ := h4
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun g hg => ?_⟩
  have H := h g hg.1 ((lt_min_iff.mp hg.2).1.le)
  have hc : GradientClosable (criticalLaw g) := hclose g ⟨hg.1, (lt_min_iff.mp hg.2).2⟩
  obtain ⟨hG, hshift, _, _⟩ := H.2.2.2.2.2.2.2
  have hfree : IsFreeState g (criticalMass g) (criticalLaw g) := H.2.1 _
  let : IsProbabilityMeasure (criticalLaw g) := hG.1.1
  have hprob (x : Site) (η : Field) :=
    H.1 (criticalMass g) 0 {x} η
  obtain ⟨C, hC⟩ := Grad.mean_gradient_bound hG.1 hfree hshift hprob
  have hspin (F : L2 (criticalLaw g)) (hF : F ∈ spinSet (criticalLaw g)) :
      ∃ w : Ell2, (F, Lp.const 2 (criticalLaw g) w) ∈ gradGraph (criticalLaw g) := by
    obtain ⟨x, hx⟩ := hF
    exact ⟨lp.single 2 x 1, Grad.spin_constant_gradient (criticalLaw g) F x hx⟩
  have hd := Grad.slow_domain_dense (criticalLaw g) C hC hspin
    (Grad.grad_domain_dense (criticalLaw g))
  exact ⟨hG.1.1, hc, ⟨C, hC⟩, hd, Grad.slow_resolvent (criticalLaw g) C hC hd⟩

end Phi44.Proofs
