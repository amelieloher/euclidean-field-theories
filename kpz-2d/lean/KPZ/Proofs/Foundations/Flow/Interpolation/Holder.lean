module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hölder bounds for the interpolation estimates

Uniform seminorm bounds imply integrability of products and bounds on
their expectations. The estimates also apply to jointly measurable families of
integrands before exchanging the path and noise integrals.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.InterpolationProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hölder in extended seminorms for two real-valued functions. -/
public theorem norm_mul {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (fun ω => f ω * g ω) r P ≤ eLpNorm f p P * eLpNorm g q P := by
  simpa only [one_mul] using
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (p := p) (q := q) (r := r)
      (· * ·) 1 continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [enorm_mul, one_mul]))

/-- Convert a first seminorm bound to an integrable absolute-moment bound. -/
public theorem norm_one_bound {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm f 1 P ≤ ENNReal.ofReal C) :
    Integrable f P ∧ ∫ ω, ‖f ω‖ ∂P ≤ C := by
  have hi := memLp_one_iff_integrable.mp (h.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)

/-- A uniformly integrable family on a finite parameter space is integrable
on the product measure when its first moments are uniformly bounded. -/
public theorem integrable_family {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] [SFinite P] {f : A × Ω → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, eLpNorm (fun ω => f (a, ω)) 1 P ≤ ENNReal.ofReal C) :
    Integrable f (μ.prod P) := by
  have hb (a : A) := norm_one_bound (hf.comp measurable_prodMk_left) hC (h a)
  refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨ae_of_all _ fun a => (hb a).1, ?_⟩
  exact (integrable_const C).mono'
    (hf.stronglyMeasurable.norm.integral_prod_right' (ν := P)).aestronglyMeasurable
    (ae_of_all _ fun a => (Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)).trans_le
      (hb a).2)

end KPZ.Foundations.InterpolationProof
