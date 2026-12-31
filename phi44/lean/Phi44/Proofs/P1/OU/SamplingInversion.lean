module

public import Phi44.Defs.P1b.Dynamics
public import Phi44.Defs.Fnd.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fourier inversion at the rescaled lattice samples

Mathlib's Fourier transform places the factor 2π in the exponential.
The angular-frequency convention of paper line 4936 shifts that factor
to the inverse integral and yields the symbol R times the transform at Rp.
-/

open MeasureTheory
open scoped FourierTransform

namespace Phi44.Proofs

/-- The angular-frequency transform of a real Schwartz function,
with the convention of paper line 4936. -/
@[expose] public noncomputable def ouAngularFourier (h : SchwartzTestFn) (p : Fin 4 → ℝ) : ℂ :=
  (𝓕 (h.postcompCLM Complex.ofRealCLM)) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 p)

/-- The rescaled symbol is continuous. -/
public theorem ou_angularFourier_continuous (h : SchwartzTestFn) :
    Continuous (ouAngularFourier h) := by
  refine (SchwartzMap.continuous _).comp ?_
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).const_smul ((2 * Real.pi)⁻¹)

/-- The inverse Fourier integral of the symbol at a lattice site is the
sample R⁻³ h(x/R) used in paper line 4948. -/
public theorem ou_inverse_scaled_symbol (h : SchwartzTestFn) {R : ℝ} (hR : 0 < R) (x : Site) :
    fourierIntegral4 (fun p => (R : ℂ) * ouAngularFourier h (R • p)) (fun k => (x k : ℝ)) =
      ((R⁻¹ ^ 3 * h (R⁻¹ • WithLp.toLp 2 (fun k => (x k : ℝ))) : ℝ) : ℂ) := by
  let f := h.postcompCLM Complex.ofRealCLM
  let y : Space := R⁻¹ • WithLp.toLp 2 (fun k => (x k : ℝ))
  let s := R / (2 * Real.pi)
  have hs : 0 < s := div_pos hR (by positivity)
  let G := fun v : Space =>
    Complex.exp ((↑(2 * Real.pi * @inner ℝ Space _ v y) : ℂ) * Complex.I) * (𝓕 f) v
  have hInv : ∫ v, G v = (h y : ℂ) := by
    have hh := congrArg (fun g : SchwartzMap Space ℂ => g y) (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap Space ℂ) f)
    change (𝓕⁻ (𝓕 f)) y = _ at hh
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hh
    simpa only [G, f, smul_eq_mul, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply] using hh
  have hchange : (∫ p : Fin 4 → ℝ, G (s • WithLp.toLp 2 p)) =
      s⁻¹ ^ 4 • ∫ v, G v := by
    rw [(PiLp.volume_preserving_toLp (Fin 4)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun v : Space => G (s • v))]
    rw [Measure.integral_comp_smul_of_nonneg volume G s (hR := hs.le), finrank_euclideanSpace_fin, inv_pow]
  unfold fourierIntegral4
  have he (p : Fin 4 → ℝ) :
      (R : ℂ) * ouAngularFourier h (R • p) * Complex.exp ((∑ k, p k * (x k : ℝ) : ℝ) * Complex.I) =
      (R : ℂ) * G (s • WithLp.toLp 2 p) := by
    have harg : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 (R • p) : Space) = s • WithLp.toLp 2 p := by
      ext k
      change (2 * Real.pi)⁻¹ * (R * p k) = s * p k
      rw [show s = R * (2 * Real.pi)⁻¹ from div_eq_mul_inv ..]
      ring
    have hphase : 2 * Real.pi * @inner ℝ Space _ (s • WithLp.toLp 2 p) y =
        ∑ k, p k * (x k : ℝ) := by
      rw [real_inner_smul_left, real_inner_smul_right]
      have hsc : 2 * Real.pi * s * R⁻¹ = 1 := by
        dsimp [s]
        field_simp [Real.pi_ne_zero, hR.ne']
      rw [← mul_assoc, ← mul_assoc, hsc, one_mul]
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [ouAngularFourier, harg]
    unfold G
    rw [hphase]
    ring
  simp_rw [he, integral_const_mul, hchange, hInv, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv]
  push_cast
  change ((2 * (Real.pi : ℂ))⁻¹ ^ 4) * ((R : ℂ) * ((s : ℂ)⁻¹ ^ 4 * (h y : ℂ))) =
    (R : ℂ)⁻¹ ^ 3 * (h y : ℂ)
  have he' : (s : ℂ) = (R : ℂ) / (2 * (Real.pi : ℂ)) := by simp [s]
  rw [he']
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hR', hpi']

end Phi44.Proofs
