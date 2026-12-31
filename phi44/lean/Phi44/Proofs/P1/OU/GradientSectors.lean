module

public import Phi44.Defs.S1314.Symbol
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Orthogonality of gradients in distinct momentum sectors

The gradient formula of paper line 4969 is a phase times the translate of
a single-site function. Translation invariance reduces the field pairing
of two such gradients to the orthogonality of the torus characters, as
used in lines 4954 and 4971.
-/

open Filter MeasureTheory
open scoped ComplexConjugate

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- Distinct phased-gradient sectors have zero field inner product.
The componentwise phase identities may hold almost everywhere. -/
public theorem ou_gradient_sector_orthogonal {μ : Measure (TorusField L)}
    (hShift : ∀ x : TorusSite L, MeasurePreserving (fun (φ : TorusField L) y => φ (y + x)) μ μ)
    {j k : TorusSite L} (hjk : j ≠ k)
    {U V : TorusField L → ℂ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    {G H : TorusField L → TorusSite L → ℂ}
    (hG : ∀ x, ∀ᵐ φ ∂μ, G φ x = Complex.exp (wavePhase j x * Complex.I) * torusShift L x U φ)
    (hH : ∀ x, ∀ᵐ φ ∂μ, H φ x = Complex.exp (wavePhase k x * Complex.I) * torusShift L x V φ) :
    l2InnerField μ G H = 0 := by
  let χ (j x : TorusSite L) := Complex.exp (wavePhase j x * Complex.I)
  let p := fun φ => conj (U φ) * V φ
  have hp : Integrable p μ := by
    refine (hU.norm.integrable_mul hV.norm).mono' ?_ (Eventually.of_forall fun φ => ?_)
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable hU.aestronglyMeasurable).mul
        hV.aestronglyMeasurable
    · simp only [p, norm_mul, Complex.norm_conj, Pi.mul_apply, le_rfl]
  have hae : ∀ᵐ φ ∂μ, ∀ x, conj (G φ x) * H φ x =
      (conj (χ j x) * χ k x) * torusShift L x p φ := by
    rw [eventually_all]
    intro x
    filter_upwards [hG x, hH x] with φ hg hh
    rw [hg, hh, map_mul]
    dsimp only [χ, p, torusShift]
    ring
  have hInt (x : TorusSite L) : Integrable (fun φ => (conj (χ j x) * χ k x) *
      torusShift L x p φ) μ := by
    have hh := hp
    rw [← (hShift x).map_eq] at hh
    exact (hh.comp_measurable (hShift x).measurable).const_mul _
  have hPair (x : TorusSite L) : (∫ φ, torusShift L x p φ ∂μ) = ∫ φ, p φ ∂μ := by
    have hh := hp.aestronglyMeasurable
    rw [← (hShift x).map_eq] at hh
    simpa only [torusShift, (hShift x).map_eq] using
      (integral_map (hShift x).measurable.aemeasurable hh).symm
  have hχ : (∑ x : TorusSite L, conj (χ j x) * χ k x) = 0 := by
    have he := (torusFourier L).1 k j
    simp only [ite_eq_right hjk.symm] at he
    calc
      _ = ∑ x : TorusSite L, χ k x * conj (χ j x) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = 0 := by
        simpa only [χ, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_neg, mul_comm Complex.I] using he
  unfold l2InnerField
  rw [integral_congr_ae (hae.mono fun φ h => Finset.sum_congr rfl fun x _ => h x),
    integral_finsetSum _ (fun x _ => hInt x)]
  simp_rw [integral_const_mul, hPair]
  rw [← Finset.sum_mul, hχ, zero_mul]

end Phi44.Proofs
