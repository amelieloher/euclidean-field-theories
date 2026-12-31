module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8b.Zstep.GaussianMoments

/-! # Integrability of the error Hessian under the Gaussian reference -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

/-- The order-two error bound is an integrable majorant for the Hessian
entries under the reference Gaussian. -/
public theorem zstep_hessian_integrable {r ν t V L : ℝ} 
    (hC : (refCov b m N ν t).PosDef) (hV : ∀ u, refCov b m N ν t u u ≤ V)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ 2 H) (h₂ : DerivBound r 2 H L)
    (x y : TorusSite N) :
    Integrable (fun φ => hessian H φ x y) (refLaw b m N ν t) := by
  have hEnv : Integrable (envGrowth r 1 ![x, y]) (refLaw b m N ν t) := by
    unfold envGrowth
    refine integrable_finsetSum _ fun v _ => Integrable.const_mul ?_ _
    simp only [Real.exp_add]
    refine integrable_finsetSum _ fun u _ => ?_
    have h := (zstep_refLaw_site_exp_abs (q := 1) hC u (hV u)).1
    exact (by simpa only [one_mul] using h.const_mul (Real.exp (-r * torusDist v u)))
  have hi := hEnv.const_mul L
  apply hi.mono' _ (ae_of_all _ fun φ => ?_)
  · unfold hessian derivEntry
    simp only [Matrix.of_apply]
    have hc := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => TorusField N) ℝ
      (fun i => Pi.single (![x, y] i) 1)).continuous.comp (hH.continuous_iteratedFDeriv le_rfl)
    exact hc.aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact h₂ φ ![x, y]

end Phi44.Proofs
