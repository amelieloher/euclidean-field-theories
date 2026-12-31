module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.Lattice
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! The form energy estimate in Lemma 12.8, paper line 4339. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.S12Testing

variable {N : ℕ} {μ : Measure (TorusField N)}

public theorem norm_toLp_eq_sqrt_sqNorm {f : TorusField N → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (sqNorm μ f).toReal := by
  rw [exports_sqNorm_eq_lpNorm_sq hf, ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_sq (lpNorm_nonneg), Lp.norm_toLp, toReal_eLpNorm]

private theorem gradient_energy [NeZero N] {v : TorusField N → TorusSite N → ℂ}
    (hv : ∀ x, MemLp (fun φ => v φ x) 2 μ) :
    l2InnerField μ v v = ((sqNormField μ v).toReal : ℂ) := by
  have hn (φ : TorusField N) (x : TorusSite N) :
      conj (v φ x) * v φ x = (‖v φ x‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hi : Integrable (fun φ => ∑ x, ‖v φ x‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hv i).aestronglyMeasurable).mp (hv i)
  unfold l2InnerField sqNormField
  simp_rw [hn, ← Complex.ofReal_sum, integral_complex_ofReal]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) hi.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro φ
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Testing with the solution bounds the mass term and the squared gradient. -/
public theorem form_energy [NeZero N] {S : Set (TorusField N → ℂ)} {f z : TorusField N → ℂ}
    {v : TorusField N → TorusSite N → ℂ} {s : ℝ} (hs : 0 < s)
    (hz : sqNorm μ z ≤ 1) (hf : IsFormResolvent μ S s z f v) :
    s * Real.sqrt (sqNorm μ f).toReal ≤ 1 ∧
      (sqNormField μ v).toReal ≤ Real.sqrt (sqNorm μ f).toReal := by
  have hfn := norm_toLp_eq_sqrt_sqNorm hf.2.2.1.1
  have hzn := norm_toLp_eq_sqrt_sqNorm hf.1
  have hz1 : Real.sqrt (sqNorm μ z).toReal ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_mono ENNReal.one_ne_top hz))
  have he := hf.2.2.2 f v hf.2.1 hf.2.2.1
  rw [gradient_energy hf.2.2.1.2.1, ← exports_l2Inner_toLp hf.2.2.1.1 hf.2.2.1.1,
    ← exports_l2Inner_toLp hf.2.2.1.1 hf.1, inner_self_eq_norm_sq_to_K] at he
  rw [← RCLike.ofReal_pow, hfn] at he
  have heReal := congrArg Complex.re he
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at heReal
  change (sqNormField μ v).toReal + s * (Real.sqrt (sqNorm μ f).toReal) ^ 2 =
    (⟪hf.2.2.1.1.toLp f, hf.1.toLp z⟫_ℂ).re at heReal
  have hb := (Complex.re_le_norm ⟪hf.2.2.1.1.toLp f, hf.1.toLp z⟫_ℂ).trans
    (norm_inner_le_norm (hf.2.2.1.1.toLp f) (hf.1.toLp z))
  rw [hfn, hzn] at hb
  have hr := Real.sqrt_nonneg (sqNorm μ f).toReal
  have hle := hb.trans (mul_le_of_le_one_right hr hz1)
  have hv := ENNReal.toReal_nonneg (a := sqNormField μ v)
  constructor
  · rcases hr.eq_or_lt with h | h
    · simp [← h]
    · apply le_of_mul_le_mul_right _ h
      rw [mul_assoc, ← pow_two, one_mul]
      linarith only [heReal, hle, hv]
  · have hn := mul_nonneg hs.le (sq_nonneg (Real.sqrt (sqNorm μ f).toReal))
    linarith only [heReal, hle, hn]

end Phi44.Proofs.S12Testing
