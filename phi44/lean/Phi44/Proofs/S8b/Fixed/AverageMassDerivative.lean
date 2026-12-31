module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.Growth
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.Expand.Average
import Phi44.Proofs.S8b.FlowDiff.Mixed
import Phi44.Proofs.S8b.Fixed.MassDomination
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Taking a bare-mass derivative inside a reference average with the
localized bounds of paper lines 2417 and 2438. -/

open Filter MeasureTheory Finset Set
open scoped ContDiff Topology

namespace Phi44.Proofs.Fixed

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

private theorem integrable_envelope {ρ : ℝ} {k : ℕ} (ys : Fin k → TorusSite N)
    (he : ∀ z, Integrable (fun φ => Real.exp |φ z|) μ) :
    Integrable (envGrowth ρ 1 ys) μ := by
  have heq (φ : TorusField N) : envGrowth ρ 1 ys φ =
      ∑ x, Real.exp (-ρ * ∑ i, torusDist x (ys i)) *
        ∑ z, Real.exp (-ρ * torusDist x z) * Real.exp |φ z| := by
    simp only [envGrowth, Pi.one_apply, one_mul, Real.exp_add]
  change Integrable (fun φ => envGrowth ρ 1 ys φ) μ
  simp_rw [heq]
  exact integrable_finsetSum _ fun x _ =>
    (integrable_finsetSum _ fun z _ => (he z).const_mul _).const_mul _

/-- Smooth field entries dominated by a local exponential envelope are
integrable and their means retain the envelope. -/
public theorem mean_entry_bound {ρ B E : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hexp : ∀ z, Integrable (fun φ => Real.exp |φ z|) μ ∧ (∫ φ, Real.exp |φ z| ∂μ) ≤ E)
    {k : ℕ} {F : TorusField N → ℝ} (hF : ContDiff ℝ k F) (hjet : DerivBound ρ k F B)
    (ys : Fin k → TorusSite N) :
    Integrable (fun φ => derivEntry k F φ ys) μ ∧
      |∫ φ, derivEntry k F φ ys ∂μ| ≤ B * (E * convexExpMass ρ) * env ρ 1 ys := by
  have hs : Continuous (fun φ => derivEntry k F φ ys) := by
    unfold derivEntry
    exact (ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => Pi.single (ys i) 1)).continuous.comp
      (hF.continuous_iteratedFDeriv le_rfl)
  have hi := ((integrable_envelope ys (fun z => (hexp z).1)).const_mul B).mono'
    hs.aestronglyMeasurable (ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact hjet φ ys)
  exact ⟨hi, Expand.average_envelope hρ hB hE ys (fun z => (hexp z).1)
    (fun z => (hexp z).2) hi (fun φ => hjet φ ys)⟩

/-- Differentiate an averaged field derivative in the bare mass.
The reference is fixed during this derivative. -/
public theorem hasDerivAt_mean_entry {U : Set ℝ} (hU : IsOpen U)
    {F : ℝ → TorusField N → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    {ρ B : ℝ} {k : ℕ} (ys : Fin k → TorusSite N)
    (hexp : ∀ z, Integrable (fun φ => Real.exp |φ z|) μ)
    (hjet : ∀ l ∈ U, DerivBound ρ k (fun φ => deriv (fun a => F a φ) l) B)
    {l : ℝ} (hl : l ∈ U) (hi : Integrable (fun φ => derivEntry k (F l) φ ys) μ) :
    HasDerivAt (fun a => ∫ φ, derivEntry k (F a) φ ys ∂μ)
      (∫ φ, derivEntry k (fun ψ => deriv (fun a => F a ψ) l) φ ys ∂μ) l := by
  let D (a : ℝ) (φ : TorusField N) := deriv (fun u => F u φ) a
  have hD : ContDiff ℝ ∞ (Function.uncurry D) := mass_derivative_smooth hF
  have hme {G : ℝ → TorusField N → ℝ} (hG : ContDiff ℝ ∞ (Function.uncurry G)) (a : ℝ) :
      AEStronglyMeasurable (fun φ => derivEntry k (G a) φ ys) μ :=
    ((flowDiff_entry_contDiff hG k ys).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hd (a : ℝ) (φ : TorusField N) :
      HasDerivAt (fun u => derivEntry k (F u) φ ys) (derivEntry k (D a) φ ys) a := by
    have he : bareDeriv 1 0 F a = D a := by
      funext x
      simp only [bareDeriv, pow_zero, inv_one, one_pow, one_mul, D]
    simpa only [he, pow_zero, one_pow, one_mul] using
      flowDiff_entry_hasDerivAt_mass (b := 1) 0 hF k ys a φ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds hl)
    (Eventually.of_forall (hme hF)) hi (hme hD l)
    (ae_of_all _ fun φ a ha => by rw [Real.norm_eq_abs]; exact hjet a ha φ ys)
    ((integrable_envelope ys hexp).const_mul B) (ae_of_all _ fun φ a _ => hd a φ)).2

end Phi44.Proofs.Fixed
