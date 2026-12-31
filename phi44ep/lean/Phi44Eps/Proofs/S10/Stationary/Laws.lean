module

public import Phi44Eps.Proofs.S10.LatticeOperations.Atoms
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Positive measures with countably many atoms

Paper `paper/phi44eps.tex`, lines 1787–1815. `law w p = ∑_i w_i δ_{p_i}` for nonnegative weights `w`. The measures `P_R`, `K_R`, `μ_{n,R}` have this form. An identity of the signed measures `atoms` of the
operations of the flow is one of the positive measures, and so it holds for integrals of functions that are not bounded.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedStationary

open LatticeOps

variable {ι κ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The measure `∑_i w_i δ_{p_i}` for nonnegative weights. -/
@[expose] noncomputable def law (w : ι → ℝ) (p : ι → X) : Measure X := Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)

theorem lintegral_law (w : ι → ℝ) (p : ι → X) {f : X → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂law w p = ∑' i, ENNReal.ofReal (w i) * f (p i) := by
  rw [law, lintegral_sum_measure]
  exact tsum_congr fun i => by rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

theorem law_finite {w : ι → ℝ} (hw : Summable fun i => |w i|) (p : ι → X) : IsFiniteMeasure (law w p) := by
  constructor
  have h := lintegral_law w p (measurable_const (a := (1 : ℝ≥0∞)))
  rw [lintegral_one] at h
  rw [h]
  simp only [mul_one]
  exact (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hw.tsum_ofReal_ne_top.lt_top

theorem atoms_eq {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (p : ι → X) : atoms w p = signedDiff (law w p) 0 := by
  have h (i : ι) : ENNReal.ofReal (-w i) • Measure.dirac (p i) = 0 := by rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 (h0 i)), zero_smul]
  simp only [atoms, h, Measure.sum_zero, law]

/-- Equal signed measures with nonnegative weights are equal as positive measures. -/
theorem law_ext {w : ι → ℝ} {v : κ → ℝ} {p : ι → X} {q : κ → X} (h0 : ∀ i, 0 ≤ w i) (h0' : ∀ i, 0 ≤ v i) (hw : Summable fun i => |w i|) (hv : Summable fun i => |v i|)
    (h : atoms w p = atoms v q) : law w p = law v q := by
  have := law_finite hw p
  have := law_finite hv q
  refine Measure.ext fun s hs => ?_
  have h1 := congrArg (fun μ : SignedMeasure X => μ s) h
  simp only [atoms_eq h0, atoms_eq h0', signedDiff_apply _ _ hs, measureReal_zero_apply, sub_zero] at h1
  rwa [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h1

theorem law_map (w : ι → ℝ) (p : ι → X) {φ : X → Y} (hφ : Measurable φ) : (law w p).map φ = law w fun i => φ (p i) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hφ, lintegral_law _ _ (f := fun x => f (φ x)) (hf.comp hφ), lintegral_law _ _ hf]

theorem law_equiv (w : ι → ℝ) (p : ι → X) (e : κ ≃ ι) : law (fun k => w (e k)) (fun k => p (e k)) = law w p := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_law _ _ hf, lintegral_law _ _ hf]
  exact e.tsum_eq fun i => ENNReal.ofReal (w i) * f (p i)

theorem law_prod {w : ι → ℝ} {v : κ → ℝ} (h0 : ∀ i, 0 ≤ w i) (hw : Summable fun i => |w i|) (hv : Summable fun i => |v i|) (p : ι → X) (q : κ → Y) :
    (law w p).prod (law v q) = law (fun k : ι × κ => w k.1 * v k.2) fun k => (p k.1, q k.2) := by
  have := law_finite hw p
  have := law_finite hv q
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_prod _ hf.aemeasurable, lintegral_law _ _ hf.lintegral_prod_right', lintegral_law _ _ hf, ENNReal.tsum_prod']
  refine tsum_congr fun i => ?_
  rw [lintegral_law _ _ (f := fun y => f (p i, y)) (hf.comp measurable_prodMk_left), ← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => by rw [ENNReal.ofReal_mul (h0 i), mul_assoc]

/-- The integral of an integrable function against `law w p`, as an absolutely convergent sum. -/
theorem integral_law [MeasurableSingletonClass X] {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) {p : ι → X} {f : X → ℝ} (hf : Integrable f (law w p)) :
    HasSum (fun i => w i * f (p i)) (∫ x, f x ∂law w p) := by
  unfold law at hf ⊢
  have h := hasSum_integral_measure hf
  simpa only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 _), smul_eq_mul] using h

theorem integrable_law [MeasurableSingletonClass X] {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (p : ι → X) {f : X → ℝ} (hf : Measurable f)
    (hs : Summable fun i => |w i * f (p i)|) : Integrable f (law w p) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_law _ _ hf.enorm]
  refine lt_of_le_of_lt (le_of_eq (tsum_congr fun i => ?_)) hs.tsum_ofReal_ne_top.lt_top
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (h0 i), abs_mul, abs_of_nonneg (h0 i)]

end Phi44Eps.Proofs.FixedStationary
