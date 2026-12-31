module

public import SigmaModel.Proofs.Bg.Oper.Insertion.Trace
public import SigmaModel.Proofs.Bg.Oper.Powers.SpectralPowers

/-! Spectral comparison of two insertions for PointTailShorten (L7815–L7829). -/

public section

open scoped InnerProductSpace

namespace SigmaModel.PointTailShorten

open Bg

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Integer-power expansion of a trace with two self-adjoint insertions. -/
theorem insertion_expansion (A M N : E →L[ℂ] E) (e : HilbertBasis ι ℂ E)
    (ev : ι → ℝ) (he : TraceClass.IsEigenbasis A e ev)
    (hs : Summable (fun i => ev i ^ 2)) (hM : M.adjoint = M) (a b : ℕ)
    (hab : 2 ≤ a + b) :
    let f := fun ij : ι × ι => ev ij.1 ^ a * ev ij.2 ^ b *
      (star (⟪e ij.2, M (e ij.1)⟫_ℂ) * ⟪e ij.2, N (e ij.1)⟫_ℂ).re
    Summable f ∧ (traceInBasis e (A ^ a * M * A ^ b * N)).re = ∑' ij, f ij := by
  intro f
  obtain ⟨P, hP⟩ := TraceSpectralPowers.proof E A ι e ev he
  have hpow := (TracePowerLaws.proof E A ι e ev P he hP).1
  have htr := (TraceTwoInsertion.proof E A ι e ev P he hP hs
    a b M N (by positivity) (by positivity) (by exact_mod_cast hab)).2
  rw [hpow, hpow, hM] at htr
  have hterm (ij : ι × ι) : (TraceClass.twoInsertion e ev a b M N ij).re = f ij := by
    unfold TraceClass.twoInsertion f
    rw [Real.rpow_natCast, Real.rpow_natCast, mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
  have hsum := Complex.reCLM.summable htr.1
  change Summable (fun ij => (TraceClass.twoInsertion e ev a b M N ij).re) at hsum
  simp only [hterm] at hsum
  refine ⟨hsum, ?_⟩
  rw [htr.2, Complex.re_tsum htr.1]
  exact tsum_congr hterm

private theorem re_cross_le (z w : ℂ) :
    (star z * w).re ≤ ((star z * z).re + (star w * w).re) / 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

/-- Removing (m) powers from each side of the spectral expansion. The cap bounds
the deleted powers on all pairs except the top-top pair, whose insertion vanishes.
The arithmetic mean of the two diagonal insertion traces controls the mixed one. -/
theorem insertion_shorten (A M N : E →L[ℂ] E) (e : HilbertBasis ι ℂ E)
    (ev : ι → ℝ) (he : TraceClass.IsEigenbasis A e ev)
    (hs : Summable (fun i => ev i ^ 2)) (hM : M.adjoint = M) (hN : N.adjoint = N)
    (top : ι) (hz : ⟪e top, M (e top)⟫_ℂ = 0)
    (a b m : ℕ) (hm₁ : m ≤ a) (hm₂ : m ≤ b) (hab : 2 ≤ a - m + (b - m))
    (d : ℝ) (hd : 0 ≤ d)
    (hcap : ∀ i j, i ≠ top ∨ j ≠ top → ev i ^ m * ev j ^ m ≤ d) :
    (traceInBasis e (A ^ a * M * A ^ b * N)).re ≤ d *
      ((traceInBasis e (A ^ (a - m) * M * A ^ (b - m) * M)).re +
       (traceInBasis e (A ^ (a - m) * N * A ^ (b - m) * N)).re) / 2 := by
  obtain ⟨hMN, htMN⟩ := insertion_expansion A M N e ev he hs hM a b (by omega)
  obtain ⟨hMM, htMM⟩ := insertion_expansion A M M e ev he hs hM (a-m) (b-m) hab
  obtain ⟨hNN, htNN⟩ := insertion_expansion A N N e ev he hs hN (a-m) (b-m) hab
  rw [htMN, htMM, htNN, ← hMM.tsum_add hNN, ← tsum_mul_left, ← tsum_div_const]
  apply Summable.tsum_le_tsum _ hMN ((hMM.add hNN).mul_left d |>.div_const 2)
  rintro ⟨i,j⟩
  dsimp only
  let z := ⟪e j, M (e i)⟫_ℂ
  let w := ⟪e j, N (e i)⟫_ℂ
  have hw (s : ℂ) : 0 ≤ (star s * s).re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg s.re, sq_nonneg s.im]
  have hi := (he i).1.1
  have hj := (he j).1.1
  let p := ev i ^ (a - m) * ev j ^ (b - m)
  have hp : 0 ≤ p := mul_nonneg (pow_nonneg hi _) (pow_nonneg hj _)
  have hfac : ev i ^ a * ev j ^ b = (ev i ^ m * ev j ^ m) * p := by
    dsimp [p]
    rw [show a = m + (a - m) by omega, show b = m + (b - m) by omega]
    simp only [pow_add]
    rw [show m + (a - m) - m = a - m by omega,
      show m + (b - m) - m = b - m by omega]
    ring
  change ev i ^ a * ev j ^ b * (star z * w).re ≤
    d * (p * (star z * z).re + p * (star w * w).re) / 2
  by_cases h : i ≠ top ∨ j ≠ top
  · rw [hfac]
    calc
      _ ≤ (ev i ^ m * ev j ^ m) * p *
          (((star z * z).re + (star w * w).re) / 2) :=
        mul_le_mul_of_nonneg_left (re_cross_le z w)
          (mul_nonneg (mul_nonneg (pow_nonneg hi _) (pow_nonneg hj _)) hp)
      _ ≤ d * p * (((star z * z).re + (star w * w).re) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcap i j h) hp)
          (by positivity [hw z, hw w])
      _ = _ := by ring
  · push Not at h
    have hz' : z = 0 := by simpa only [z, h.1, h.2] using hz
    rw [hz']
    simp only [star_zero, zero_mul, Complex.zero_re, mul_zero, zero_add]
    positivity [hw w]

end SigmaModel.PointTailShorten
