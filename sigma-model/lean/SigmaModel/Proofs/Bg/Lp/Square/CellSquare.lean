module

public import SigmaModel.Proofs.Bg.Lp.Square.Moments
public import SigmaModel.Proofs.Bg.Lp.Square.Scalar
public import SigmaModel.Statements.Bg.Lp.CellSquare

/-!
# The squared `L^p` bound and its cell sum

Proves `LpCellSquare.Stmt` at L4224–L4231.

-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace SigmaModel.Bg.LpCellSquare

open LpSquare

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {p : ℝ} {v w : Ω → E}

private theorem lpNorm_power (hp : 0 < p) (hv : MemLp v (ENNReal.ofReal p) μ) (r : ℝ) :
    lpNorm v (ENNReal.ofReal p) μ ^ r = moment μ p v ^ (r / p) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) ENNReal.ofReal_ne_top
    hv.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  change (moment μ p v ^ p⁻¹) ^ r = _
  rw [← Real.rpow_mul moment_nonneg]
  congr 1
  ring

variable [InnerProductSpace ℝ E]

private theorem moment_add_two (hv : MemLp v (ENNReal.ofReal 2) μ)
    (hw : MemLp w (ENNReal.ofReal 2) μ) :
    moment μ 2 (v + w) = moment μ 2 v +
      2 * (∫ ω, pairing 2 (v ω) (w ω) ∂μ) + moment μ 2 w := by
  have hv2 : Integrable (fun ω => ‖v ω‖ ^ 2) μ := by
    simpa only [Real.rpow_two] using integrable_norm_power zero_lt_two hv
  have hw2 : Integrable (fun ω => ‖w ω‖ ^ 2) μ := by
    simpa only [Real.rpow_two] using integrable_norm_power zero_lt_two hw
  have hpair := integrable_pairing le_rfl hv hw
  simp only [pairing, sub_self, Real.rpow_zero, one_mul] at hpair
  simp only [moment, Real.rpow_two, Pi.add_apply, norm_add_sq_real, pairing,
    sub_self, Real.rpow_zero, one_mul]
  have hsum := integral_add (hv2.add (hpair.const_mul 2)) hw2
  simp only [Pi.add_apply] at hsum
  rw [hsum, integral_add hv2 (hpair.const_mul 2), integral_const_mul]

private theorem moment_quadratic_positive (hp : 2 < p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hw : MemLp w (ENNReal.ofReal p) μ) (hpos : 0 < moment μ p v) :
    moment μ p (v + w) ^ (2 / p) ≤ moment μ p v ^ (2 / p) +
      2 * moment μ p v ^ (2 / p - 1) * (∫ ω, pairing p (v ω) (w ω) ∂μ) +
      (p - 1) * moment μ p w ^ (2 / p) := by
  let A (t : ℝ) := moment μ p (v + t • w)
  let B (t : ℝ) := ∫ ω, pairing p (v ω + t • w ω) (w ω) ∂μ
  let D (t : ℝ) := ∫ ω, curvature p (v ω + t • w ω) (w ω) ∂μ
  let C := (p - 1) * moment μ p w ^ (2 / p)
  have hC : 0 ≤ C :=
    mul_nonneg (by linarith) (Real.rpow_nonneg moment_nonneg _)
  have hD (t : ℝ) : D t ≤ A t ^ (1 - 2 / p) * C :=
    integral_curvature_le hp (hv.add (hw.const_smul t)) hw
  have hA0 : 0 < A 0 := by simpa only [A, zero_smul, add_zero] using hpos
  have h := moment_power_tangent (A := A) (B := B) (D := D)
    hp.le hC (fun _ => moment_nonneg) hA0
    (hasDerivAt_moment hp.le hv hw) (hasDerivAt_pairing_integral hp hv hw) hD
  simpa only [A, B, C, one_smul, zero_smul, add_zero] using h

private theorem moment_quadratic_zero (hp : 2 ≤ p) (hv : MemLp v (ENNReal.ofReal p) μ)
    (hz : moment μ p v = 0) :
    moment μ p (v + w) ^ (2 / p) ≤ moment μ p v ^ (2 / p) +
      2 * moment μ p v ^ (2 / p - 1) * (∫ ω, pairing p (v ω) (w ω) ∂μ) +
      (p - 1) * moment μ p w ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ᵐ ω ∂μ, ‖v ω‖ ^ p = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => by positivity)
      (integrable_norm_power hp0 hv)).1 hz
  have hvae : ∀ᵐ ω ∂μ, v ω = 0 :=
    hpow.mono fun _ hω => norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').1 hω)
  have hadd : moment μ p (v + w) = moment μ p w :=
    integral_congr_ae (hvae.mono fun ω hω => by simp only [Pi.add_apply, hω, zero_add])
  have hpair : (∫ ω, pairing p (v ω) (w ω) ∂μ) = 0 := by
    rw [← integral_zero Ω (μ := μ) (G := ℝ)]
    exact integral_congr_ae (hvae.mono fun ω hω =>
      by simp only [pairing, hω, inner_zero_left, mul_zero])
  rw [hadd, hz, hpair, Real.zero_rpow (div_ne_zero two_ne_zero hp0.ne'), mul_zero, add_zero,
    zero_add]
  exact le_mul_of_one_le_left (Real.rpow_nonneg moment_nonneg _) (by linarith)

private theorem quadraticBound : QuadraticBound := by
  intro Ω E _ _ _ μ p v w hp hv hw
  have hp0 : 0 < p := by linarith
  have he : (2 - p) / p = 2 / p - 1 := by field_simp
  simp only [← Real.rpow_two, lpNorm_power hp0 (hv.add hw), lpNorm_power hp0 hv,
    lpNorm_power hp0 hw, he]
  change moment μ p (v + w) ^ (2 / p) ≤ moment μ p v ^ (2 / p) +
    2 * moment μ p v ^ (2 / p - 1) * (∫ ω, pairing p (v ω) (w ω) ∂μ) +
    (p - 1) * moment μ p w ^ (2 / p)
  rcases hp.eq_or_lt with rfl | hp'
  · simpa only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, sub_self,
      Real.rpow_zero, mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using (moment_add_two hv hw).le
  · rcases (moment_nonneg (μ := μ) (p := p) (v := v)).eq_or_lt with hz | hpos
    · exact moment_quadratic_zero hp'.le hv hz.symm
    · exact moment_quadratic_positive hp' hv hw hpos

private theorem cellBound : CellBound := by
  intro Ω ι E _ _ _ _ μ p v w hp hv hw h0
  have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) => quadraticBound Ω E μ p v (w i) hp hv (hw i)
  refine hs.trans_eq ?_
  have hz : ∑ i, ∫ ω, ‖v ω‖ ^ (p - 2) * inner ℝ (v ω) (w i ω) ∂μ = 0 := by
    have hInt (i : ι) : Integrable (fun ω => ‖v ω‖ ^ (p - 2) * inner ℝ (v ω) (w i ω)) μ :=
      integrable_pairing hp hv (hw i)
    rw [← integral_finsetSum _ fun i _ => hInt i]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
    filter_upwards [h0] with ω hω
    rw [← Finset.mul_sum, ← inner_sum, hω, inner_zero_right, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz, ← Finset.mul_sum]
  simp

end SigmaModel.Bg.LpCellSquare

namespace SigmaModel.Bg

theorem LpCellSquare.proof : LpCellSquare.Stmt :=
  ⟨LpCellSquare.quadraticBound, LpCellSquare.cellBound⟩

end SigmaModel.Bg
