module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.S12.Chain
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Disintegration of the tuned observation chain

The forward and backward expectations used at lines 5256 and 5302–5316
come from the same joint law. The level-law hypothesis supplies the
integrability for the one-step Bayes computation, including at the spins.
-/

open MeasureTheory

namespace Phi44.Proofs.TwoGrad

private theorem spinDensity_of_site {L : ℕ} [NeZero L] (mass g : ℝ)
    (hs : ∀ u : ℝ, Integrable (fun s : ℝ =>
      Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)))
    (u : TorusField L) : HasGibbsDensity (spinPotential L mass g u) := by
  rw [hasGibbsDensity_iff_integrable]
  have h (x : TorusSite L) : Integrable (fun s : ℝ =>
      Real.exp (-((32 + mass / 2) * s ^ 2 + g / 4 * s ^ 4 - 64 * s * u x))) := by
    convert (hs (u x)).const_mul (Real.exp (32 * u x ^ 2)) using 1
    ext s
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [spinPotential, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [volume_pi]
  exact Integrable.fintype_prod h

/-- Level-law data and one-site integrability give the normalizers
of all the conditional laws, including the initial spin step. -/
public theorem flowDomain_from_levelLaw (h : LevelLawChain.Stmt) : FlowDomain.Stmt := by
  intro b Q M _ _ mass g hg
  obtain ⟨hspin, ⟨hlev, hstep⟩, hsite, _⟩ := h b Q M mass g hg
  exact ⟨hspin, spinDensity_of_site mass g hsite, hlev, hstep⟩

/-- The level-law hypothesis gives the joint-law identity needed for Step 6. -/
public theorem chainConsistency_from_levelLaw (h : LevelLawChain.Stmt) :
    ChainConsistency.Stmt :=
  chainConsistency_of (flowDomain_from_levelLaw h) observationPosterior

end Phi44.Proofs.TwoGrad
