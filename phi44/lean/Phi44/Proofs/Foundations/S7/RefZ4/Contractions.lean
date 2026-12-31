module

public import Phi44.Defs.Fnd.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Fourier series under the covariance integral

Absolute summability of the two links allows them to be contracted against a
covariance whose multiplier is only integrable, as in paper lines 608–611
and 790.
-/

open MeasureTheory Complex

namespace Phi44.Proofs

private noncomputable def phase (q : Fin 4 → ℝ) (z : Site) : ℂ :=
  exp (momentumDot q z * I)

private theorem phase_norm (q : Fin 4 → ℝ) (z : Site) : ‖phase q z‖ = 1 := by
  simp [phase, exp_mul_I]

private theorem phase_sub (q : Fin 4 → ℝ) (z w : Site) :
    phase q (z - w) = phase q z * phase q (-w) := by
  rw [phase, phase, phase, ← exp_add]
  congr 1
  simp only [momentumDot, Pi.sub_apply, Pi.neg_apply, Int.cast_sub, Int.cast_neg, mul_sub,
    mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Complex.ofReal_sub, Complex.ofReal_neg]
  ring

@[fun_prop] private theorem phase_measurable (z : Site) : Measurable (fun q => phase q z) := by
  unfold phase momentumDot
  fun_prop

/-- Two absolutely summable coefficients can be summed against an integrable
multiplier. Opposite Fourier signs give the difference of the two sites. -/
public theorem referenceChain_hasSum_fourierSandwich
    (K L : Site → ℂ) (A B C : (Fin 4 → ℝ) → ℂ)
    (hK : Summable (fun z => ‖K z‖)) (hL : Summable (fun w => ‖L w‖))
    (hC : IntegrableOn C brillouinZone)
    (hA : ∀ᵐ q ∂(volume.restrict brillouinZone),
      HasSum (fun z : Site => K z * exp (momentumDot q z * I)) (A q))
    (hB : ∀ᵐ q ∂(volume.restrict brillouinZone),
      HasSum (fun w : Site => L w * exp (momentumDot q (-w) * I)) (B q)) :
    HasSum (fun p : Site × Site => K p.1 * fourierCoeff4 C (p.1 - p.2) * L p.2)
      (fourierCoeff4 (fun q => A q * C q * B q) 0) := by
  let μ := volume.restrict brillouinZone
  let F (p : Site × Site) (q : Fin 4 → ℝ) := K p.1 * (C q * phase q (p.1 - p.2)) * L p.2
  let d (p : Site × Site) := ‖K p.1‖ * ‖L p.2‖
  have hd : Summable d := hK.mul_of_nonneg hL (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hn (p q) : ‖F p q‖ = d p * ‖C q‖ := by
    simp only [F, d, norm_mul, phase_norm, mul_one]
    ring
  have hFI (p) : Integrable (F p) μ := by
    apply (hC.norm.const_mul (d p)).mono'
    · unfold F
      exact (hC.aestronglyMeasurable.mul (phase_measurable _).aestronglyMeasurable).const_mul
        (K p.1) |>.mul_const (L p.2)
    · exact Filter.Eventually.of_forall fun q => (hn p q).le
  have hsum : Summable (fun p => ∫ q, ‖F p q‖ ∂μ) := by
    simp_rw [hn, integral_const_mul]
    exact hd.mul_right _
  have hpoint : ∀ᵐ q ∂μ, HasSum (fun p => F p q) (A q * C q * B q) := by
    filter_upwards [hA, hB] with q hqa hqb
    have hs : Summable (fun p : Site × Site => (K p.1 * phase q p.1) * (L p.2 * phase q (-p.2))) :=
      Summable.of_norm (by simpa only [norm_mul, phase_norm, mul_one] using hd)
    have hprod := (hqa.mul hqb hs).mul_right (C q)
    refine (show A q * B q * C q = A q * C q * B q by ring) ▸ hprod.congr_fun ?_
    intro p
    simp only [F, phase_sub]
    change _ = (K p.1 * phase q p.1) * (L p.2 * phase q (-p.2)) * C q
    ring
  have h := hasSum_integral_of_summable_integral_norm hFI hsum
  rw [integral_congr_ae (hpoint.mono fun _ hq => hq.tsum_eq)] at h
  have hh := h.mul_left (((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ)
  have hzero (q : Fin 4 → ℝ) : exp (momentumDot q 0 * I) = 1 := by simp [momentumDot]
  simp only [fourierCoeff4, hzero, mul_one]
  refine hh.congr_fun fun p => ?_
  simp only [F, phase, integral_mul_const, integral_const_mul]
  ring

end Phi44.Proofs
