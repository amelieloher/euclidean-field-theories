module

public import Phi44.Proofs.S1314.Columns.Multiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Phi44.Proofs.S1314.HRes.Form

/-!
# Square-integrable arrays for the one-form energy
-/

noncomputable section

open MeasureTheory InnerProductSpace
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
variable {K : Type} [Fintype K]

public abbrev Arrays (μ : Measure (TorusField L)) (K : Type) := PiLp 2 (fun _ : K => Lp ℂ 2 μ)

@[expose] public def toArray (f : TorusField L → K → ℂ)
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) : Arrays μ K :=
  WithLp.toLp 2 (fun i => (hf i).toLp _)

omit [NeZero L] [Fintype K] in
public theorem array_add {f g : TorusField L → K → ℂ}
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) (hg : ∀ i, MemLp (fun φ => g φ i) 2 μ) :
    toArray (f + g) (fun i => (hf i).add (hg i)) = toArray f hf + toArray g hg := by
  apply PiLp.ext
  intro i
  exact MemLp.toLp_add (hf i) (hg i)

omit [NeZero L] [Fintype K] in
public theorem array_sub {f g : TorusField L → K → ℂ}
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) (hg : ∀ i, MemLp (fun φ => g φ i) 2 μ) :
    toArray (f - g) (fun i => (hf i).sub (hg i)) = toArray f hf - toArray g hg := by
  apply PiLp.ext
  intro i
  exact MemLp.toLp_sub (hf i) (hg i)

omit [NeZero L] in
public theorem sq_integral {f : TorusField L → ℂ} (hf : MemLp f 2 μ) :
    (∫ φ, ‖f φ‖ ^ 2 ∂μ) = (sqNorm μ f).toReal := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun φ => sq_nonneg ‖f φ‖)
    hi.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro φ
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [NeZero L] in
public theorem array_integrable {f : TorusField L → K → ℂ}
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) :
    Integrable (fun φ => ∑ i, ‖f φ i‖ ^ 2) μ :=
  integrable_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hf i).aestronglyMeasurable).mp (hf i)

omit [NeZero L] in
public theorem array_norm_sq {f : TorusField L → K → ℂ}
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) :
    ‖toArray f hf‖ ^ 2 = ∫ φ, ∑ i, ‖f φ i‖ ^ 2 ∂μ := by
  rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    change ‖(hf i).toLp _‖ ^ 2 = _
    rw [sq_integral (hf i), HRes.hres_norm_sq]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [(hf i).coeFn_toLp] with φ hφ
    rw [hφ]
  · exact fun i _ => (memLp_two_iff_integrable_sq_norm (hf i).aestronglyMeasurable).mp (hf i)

omit [NeZero L] in
public theorem array_inner {f g : TorusField L → K → ℂ}
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) (hg : ∀ i, MemLp (fun φ => g φ i) 2 μ) :
    inner ℂ (toArray f hf) (toArray g hg) = l2InnerField μ f g := by
  rw [PiLp.inner_apply, l2InnerField, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℂ ((hf i).toLp _) ((hg i).toLp _) = l2Inner μ (fun φ => f φ i) (fun φ => g φ i)
    exact HRes.hres_inner_toLp (hf i) (hg i)
  · exact fun i _ => HRes.hres_pair_integrable (hf i) (hg i)

omit [NeZero L] in
public theorem array_norm_le {f g : TorusField L → K → ℂ}
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) (hg : ∀ i, MemLp (fun φ => g φ i) 2 μ)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ φ, ∑ i, ‖f φ i‖ ^ 2 ≤ A ^ 2 * ∑ i, ‖g φ i‖ ^ 2) :
    ‖toArray f hf‖ ≤ A * ‖toArray g hg‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp
  rw [mul_pow, array_norm_sq hf, array_norm_sq hg, ← integral_const_mul]
  exact integral_mono (array_integrable hf) ((array_integrable hg).const_mul _) h

omit [NeZero L] in
public theorem array_mul_symm {f g : TorusField L → K → ℂ} (θ : TorusField L → ℝ)
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) (hg : ∀ i, MemLp (fun φ => g φ i) 2 μ)
    (hθf : ∀ i, MemLp (fun φ => (θ φ : ℂ) * f φ i) 2 μ)
    (hθg : ∀ i, MemLp (fun φ => (θ φ : ℂ) * g φ i) 2 μ) :
    inner ℂ (toArray f hf) (toArray (fun φ i => (θ φ : ℂ) * g φ i) hθg) =
      inner ℂ (toArray (fun φ i => (θ φ : ℂ) * f φ i) hθf) (toArray g hg) := by
  rw [array_inner, array_inner]
  apply integral_congr_ae (ae_of_all _ fun φ => Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, Complex.conj_ofReal, mul_left_comm, mul_assoc]

end Phi44.Proofs.Columns
