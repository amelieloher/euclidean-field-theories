module

public import SigmaModel.Proofs.Cal.CancelContraction.UniformLift
public import SigmaModel.Proofs.Stiff.NinthDerivative.Integrand

/-!
# Regularity of the conditional density in CalCancelContraction, P2:L4944
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff CompactMinimumTools

/-- The input regularity and the compact residual guard suffice for differentiating
the literal conditional density. -/
theorem regular_density_of_input {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hin : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hres : ∀ V ∈ chart (2*D.tests.τ), ∀ q,
      (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) →
        q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 1/2 < ‖g.mean D.φ q Y‖) :
    RegularNinthDerivative.Regular D := by
  obtain ⟨_, _, hvalid, _, _, hstep, _, ⟨_, hcen⟩, hhist⟩ := id hin
  have hτ : 0 < D.tests.τ := hvalid.2.2.2.2.1
  have hchart (V : Config g.Y (d+1)) (hV : V ∈ chart (2 * D.tests.τ)) :
      V ∈ chart (4 * D.tests.τ) := fun e => (hV e).trans_le (by linarith)
  have hdomain : chart D.tests.τ ×ˢ (chart (2 * D.tests.τ) : Set (Config g.Y (d+1))) ⊆
      D.HistoryDomain := fun _ hp => ⟨hp.1, hchart _ hp.2⟩
  refine ⟨hvalid, hstep.1, ?_, hres, hhist.2.1.mono ?_, fun p hp => hhist.2.2.1 p (hdomain hp)⟩
  · apply contDiffOn_pi.mpr
    intro x
    have hsub : ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) ⊆
        ambientChart (chart (4 * D.tests.τ)) :=
      fun _ hu => ⟨hu.choose, hchart _ hu.choose_spec⟩
    have hx := (hcen.2.1.2.2 x).mono hsub
    exact hx.congr fun v hv => by rw [normalizedExtension_apply _ _ hv.choose,
      normalizedExtension_apply _ _ hv.choose]
  · exact fun _ hv => ⟨hv.choose, hdomain hv.choose_spec⟩

end SigmaModel.CalCancelContraction
