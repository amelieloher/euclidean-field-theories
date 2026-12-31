module

public import SigmaModel.Statements.Stiff.RegularParts
import SigmaModel.Proofs.Stiff.RegularOutput.Geometry
import SigmaModel.Proofs.Stiff.RegularOutput.LocalIntegral
import SigmaModel.Proofs.Stiff.RegularOutput.Rotation
import SigmaModel.Proofs.Stiff.InitialGrid.Pole
import SigmaModel.Proofs.Pred.Incoming.ScalarHessian

/-!
# RegularOutput
Residual support, differentiability through the wall, and the scalar Hessian.
P2:L2481, P2:L2697 and P2:L2382.
-/

public section

open MeasureTheory Set
open SigmaModel.Compact SigmaModel.CompactMinimumTools SigmaModel.Stiff
open SigmaModel.Hist SigmaModel.HistoryRegularIntegral

namespace SigmaModel

noncomputable section

namespace RegularOutput

private theorem coarse_chart_extend {R n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {V : Config (Site R R) n} (hV : V ∈ chart (2 * τ)) : V ∈ chart (4 * τ) :=
  fun e => (hV e).trans_le (by linarith)

private theorem smooth_output {g : Grid} {d j : ℕ} (D : ConditionalData g d)
    (ht : D.tests.Valid) (hτ : 0 < D.tests.τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hS : g.LocalCentres D.tests.τ j D.centres)
    {Ch ch vh : ℝ} (hZ : D.HistoryControl Ch ch vh)
    (hres : ∀ V ∈ chart (2 * D.tests.τ), ∀ q,
      (∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ) →
        q ∈ chart (D.tests.τ / 2) ∧ ∀ Y, 1 / 2 < ‖g.mean D.φ q Y‖)
    (θ : ℝ) : D.outputRegular θ := by
  have hCentre : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun V x => (D.centres V x : Amb (d+1))))
      (ambientChart (chart (2 * D.tests.τ))) := by
    apply contDiffOn_pi.mpr
    intro x
    have hsub : ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) ⊆
        ambientChart (chart (4 * D.tests.τ)) :=
      fun _ hu => ⟨hu.choose, coarse_chart_extend hτ hu.choose_spec⟩
    have hx := (hS.2.2 x).mono hsub
    exact hx.congr fun v hv => by rw [normalizedExtension_apply _ _ hv.choose,
      normalizedExtension_apply _ _ hv.choose]
  have hOne : Hist.SmoothOn (fun _ : State g.X g.Y (d+1) => (1 : ℝ))
      {r | r.1 ∈ chart D.tests.τ} := by
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
    exact normalizedExtension_apply _ _ hv.choose
  let A : RegularData g (d+1) :=
    ⟨D.φ, D.tests, D.b, D.incoming.U, D.centres, fun _ => 1, 2 * D.tests.τ,
      D.tests.τ / 2, ht, half_lt_self hτ, hU, hCentre, hOne, hres⟩
  have hsub : chart A.t.τ ×ˢ (chart A.ρ : Set (Config g.Y (d+1))) ⊆ D.HistoryDomain :=
    fun _ hp => ⟨hp.1, coarse_chart_extend hτ hp.2⟩
  have hLocal : Hist.SmoothOn D.Z (chart A.t.τ ×ˢ chart A.ρ) :=
    hZ.2.1.mono fun _ hv => ⟨hv.choose, hsub hv.choose_spec⟩
  obtain ⟨hs, hp⟩ := local_regular_integral A rfl (by omega) hLocal
    (fun p hp => hZ.2.2.1 p (hsub hp))
  refine ⟨hp, ?_⟩
  have hlog := hs.log (fun v hv => by
    rw [normalizedExtension_apply _ _ hv.choose]
    exact (hp _ hv.choose_spec).2.ne')
  refine (hlog.neg.div_const (θ * D.b)).congr (fun v hv => ?_)
  rw [normalizedExtension_apply _ _ hv.choose, normalizedExtension_apply _ _ hv.choose]
  rfl

/-- The regular factor is smooth, strictly positive and rotation-invariant in the enlarged
chart. Its output energy has a symmetric scalar Hessian with zero row sums. -/
theorem proof : RegularOutput.Stmt := by
  intro d hd φ hφ c B a vh _ hB ha _ csp _
  obtain ⟨L₀, hL₀, hgeo⟩ := support_bounds hB ha
  refine ⟨L₀, hL₀, fun L hL _ M _ M' p Cc ac _ _ hCc hac => ?_⟩
  obtain ⟨τ₀, σ₀, hτ₀, hτ₁, hσ₀, hσ₁, hgeo⟩ := hgeo L hL hCc hac
  refine ⟨τ₀, σ₀, hτ₀, hτ₁, hσ₀, hσ₁, ?_⟩
  intro tests ht hrad j Ader Ch ch _ _ g hgL D hDφ hDt hinput
  have hradD : ConditionalRadii D.tests τ₀ σ₀ := hDt.symm ▸ hrad
  have hτ : 0 < D.tests.τ := hradD.1
  obtain ⟨hg, hbump, hvalid, hprec, _, hstep, _, ⟨Sstar, hcentres⟩, hhist⟩ := hinput
  have hsupport := hgeo hgL hg hbump hprec hcentres hradD
  refine ⟨?_, fun θ _ _ => ?_⟩
  · simpa only [hDt, hDφ] using hsupport
  have hreg := smooth_output D hvalid hτ hstep.1 hcentres.2.1 hhist
    (fun V hV => (hsupport V hV).2) θ
  have hrot (r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)) (V : Config g.Y (d+1))
      (hV : V ∈ chart (2 * D.tests.τ)) : D.output θ (rotConfig r V) = D.output θ V :=
    output_rotate D hstep.2.1 hcentres.2.1 hhist.2.2.2.1 r V (coarse_chart_extend hτ hV)
  have hτ' : 0 < 2 * D.tests.τ := mul_pos (by norm_num) hτ
  obtain ⟨K, hK⟩ := CompactInitialGrid.exists_scalarHessian (by omega) hτ' ⟨hreg.2, hrot⟩
  refine ⟨hreg, ?_, K, hK, ?_⟩
  · simpa only [hDt] using hrot
  · exact CutScalarHessian.proof (d+1) g.coarse (by omega) hg.1 (2 * D.tests.τ)
      hτ' (D.output θ) K hreg.2 hrot hK

end RegularOutput
end
end SigmaModel
