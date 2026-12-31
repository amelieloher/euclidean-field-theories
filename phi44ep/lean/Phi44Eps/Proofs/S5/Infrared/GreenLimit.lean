module

public import Phi44Eps.Defs.Core.Kernels
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.RiemannSums.Singular

/-!
# The pseudo-inverse of `A` on a large torus converges to `A⁻¹` on `ℤ³`

Paper `paper/phi44eps.tex`, line 1097: "a sum over the momenta `p ≠ 0`, which converges to `⟨f,A⁻¹f⟩` since `1/ω` is integrable". Here for each entry of the kernel.
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.Infrared

/-- `cos(p·x)` for a momentum `p` of the torus depends only on the projection of `x`. -/
private theorem cos_torusRep_proj {N : ℕ} [NeZero N] (k : TorusSite N) (z : Site) :
    Real.cos (momentumDot (torusMomentum k) (torusRep (torusProj N z))) = Real.cos (momentumDot (torusMomentum k) z) := by
  have h := (Fourier.exp_momentumDot_torusRep k (torusProj N z)).trans (Fourier.exp_momentumDot_torusMomentum k z).symm
  simpa only [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h

private theorem momentumDot_add_period (p : Space) (w z : Site) :
    momentumDot (p + (2 * Real.pi) • siteToSpace w) z = momentumDot p z + ((∑ k, w k * z k : ℤ) : ℝ) * (2 * Real.pi) := by
  simp only [momentumDot, siteToSpace, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
  push_cast
  rw [sum_mul]
  exact congrArg _ (sum_congr rfl fun k _ => by ring)

/-- `A_N⁻¹(z) → A⁻¹(z)` as the side `N` of the torus tends to infinity. -/
theorem tendsto_torusGreenKernel {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (z : Site) (Ns : ℕ → ℕ) [∀ i, NeZero (Ns i)] (hN : Tendsto Ns atTop atTop) :
    Tendsto (fun i => torusGreenKernel (Ns i) ε (torusProj (Ns i) z)) atTop (𝓝 (greenKernel ε z)) := by
  have h := singularRiemannSum ε h0 h1 (fun p => Real.cos (momentumDot p z)) (by unfold momentumDot; fun_prop)
    (fun p w => by rw [momentumDot_add_period, Real.cos_add_int_mul_two_pi]) Ns hN
  simp only [latticeSymbol, mul_comm (Real.cos _)] at h
  simpa only [torusGreenKernel, torusLaplaceKernel, greenKernel, laplaceKernel, cos_torusRep_proj] using h

end Phi44Eps.Proofs.Infrared
