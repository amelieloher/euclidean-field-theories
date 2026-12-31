module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.InfVol
import Mathlib.Analysis.Analytic.Constructions

/-!
# Real restriction of the symbol in Lemma 13.8

Line 4648 recovers real analyticity by taking a reciprocal at real momenta.
The kernel and infinite-volume conclusions supply the analytic-domain
conditions for the correlations and integrals in the symbol.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44.Proofs

private noncomputable def complexMomentum : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)

/-- The nonvanishing analytic extension of the reciprocal gives real
analyticity of the symbol, as in line 4724. -/
theorem analyticOnNhd_symbol_of_reciprocal
    (A : (Fin 4 → ℝ) → ℂ) (f : (Fin 4 → ℂ) → ℂ) {R r : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (imTube r))
    (hreal : ∀ p : Fin 4 → ℝ, f (fun k => (p k : ℂ)) = ((R : ℂ) ^ 2 * A p)⁻¹)
    (hA : ∀ p, A p ≠ 0) : AnalyticOnNhd ℝ (fun p => (A p).re) Set.univ := by
  intro p _
  have hp : complexMomentum p ∈ imTube r := by
    simpa [imTube, euclidNorm, complexMomentum] using hr
  have he : AnalyticAt ℝ (fun q => f (complexMomentum q)) p :=
    ((hf _ hp).restrictScalars (𝕜 := ℝ)).comp (f := complexMomentum)
      (complexMomentum.analyticAt p)
  have hc : ∀ q : Fin 4 → ℝ,
      (R : ℂ) ^ 2 * A q ≠ 0 :=
    fun q => mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')) (hA q)
  have hEq : ∀ q, f (complexMomentum q) = ((R : ℂ) ^ 2 * A q)⁻¹ := hreal
  have hn : f (complexMomentum p) ≠ 0 := (hEq p).symm ▸ inv_ne_zero (hc p)
  have hInv := he.inv hn
  have hscale : AnalyticAt ℝ (fun q => (((R : ℂ) ^ 2)⁻¹) * (f (complexMomentum q))⁻¹) p :=
    analyticAt_const.mul hInv
  have hid : (fun q => (((R : ℂ) ^ 2)⁻¹) * (f (complexMomentum q))⁻¹) = A := by
    funext q
    rw [hEq, inv_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')),
      one_mul]
  rw [hid] at hscale
  exact (Complex.reCLM.analyticAt (A p)).comp (f := A) hscale

/-- The non-stiffness fields of `SymbolWellDefined` follow directly from the
kernel and infinite-volume conclusions. A convergent stiffness quotient
therefore supplies the remaining field. -/
theorem symbolWellDefined_of_stiffness_limit
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (φ : ℝ → Ω → Field)
    (R : ℝ)
    (hcorr : ∀ t : ℝ, 0 ≤ t → ∀ x : Site,
      Integrable (fun ω => φ 0 ω 0 * φ t ω x) P ∧
        HasDerivWithinAt (fun s => dynCorrelation φ P s x) (-dynKernel φ P t x) (Set.Ici 0) t)
    (hsum : ∀ t : ℝ, 0 ≤ t → Summable (dynKernel φ P t))
    (hint : ∀ p : Fin 4 → ℝ, IntegrableOn (dynLaplaceIntegrand φ P R p) (Set.Ioi 0))
    (hpos : ∀ p, (dynSymbolInv φ P R p).im = 0 ∧ 0 < (dynSymbolInv φ P R p).re)
    {ν : ℂ}
    (hlim : Tendsto (fun p => (dynSymbol φ P R p - dynSymbol φ P R 0) / ((euclidNorm p : ℂ) ^ 2))
      (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 ν)) :
    SymbolWellDefined φ P R := by
  refine ⟨fun t ht x => (hcorr t ht x).1, ?_, ?_, hint, hpos, ?_⟩
  · intro t ht x
    exact ((hcorr t ht.le x).2.hasDerivAt (Ici_mem_nhds ht)).differentiableAt
  · intro t ht
    have hd (x : Site) : deriv (fun s => dynCorrelation φ P s x) t = -dynKernel φ P t x :=
      ((hcorr t ht.le x).2.hasDerivAt (Ici_mem_nhds ht)).deriv
    simpa only [hd, abs_neg, ← Real.norm_eq_abs] using (hsum t ht.le).norm
  · have hlimUnder : dynStiffnessAt φ P R = ν := hlim.limUnder_eq
    rwa [hlimUnder]

end Phi44.Proofs
