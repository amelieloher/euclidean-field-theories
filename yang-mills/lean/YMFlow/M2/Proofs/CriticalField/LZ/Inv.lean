module

public import YMFlow.M2.Proofs.CriticalField.LZ.Lm
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Series.Series02

/-!
# l.criticalfield, helper: the Fourier inverse is the resolvent on the free coordinates

`invTI_dec`: a kernel `invTI O` with the bound of `IsKernelC` decays exponentially (it is translation invariant).
`isUnit_of_numRange`: for a Hermitian `S` with numerical range in `[lo, hi]` and `z` off `[lo, hi]`, `z - S` is
invertible. `isRes_free`: if the entries of `z - H` on the free coordinates are the translation invariant `T(y'-y)`,
with an invertible symbol, then the Fourier inverse `icoef` is the resolvent kernel (`IsRes`), by `conv_icoef`,
`icoef_conv` (`LZ/Fou`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ}

theorem rpow_exp_le {C c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ C * Real.exp (-(c * t)) ≤ K * Real.exp (-(c / 2 * t)) := by
  obtain ⟨K, hK0, hK⟩ := Lib.Series.one_add_pow_le_exp (b := c / 2) (by positivity) ⌈C⌉₊
  refine ⟨K, hK0, fun t ht => ?_⟩
  have h1 : (1 + t) ^ C ≤ (1 + t) ^ ⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C)
  calc (1 + t) ^ C * Real.exp (-(c * t)) ≤ (K * Real.exp (c / 2 * t)) * Real.exp (-(c * t)) :=
        mul_le_mul_of_nonneg_right (h1.trans (hK t ht)) (Real.exp_pos _).le
    _ = K * Real.exp (-(c / 2 * t)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem invTI_shift {ι : Type} [Fintype ι] [DecidableEq ι] (O : KernelC ι ι) (y y' : Pt ℤ) :
    O.invTI y y' = O.invTI 0 (y' - y) := by
  unfold KernelC.invTI; simp only [sub_zero]

/-- **The decay of the Fourier inverse.** -/
theorem invTI_dec {ι : Type} [Fintype ι] [DecidableEq ι] {O : KernelC ι ι} (h : IsKernelC O.invTI) :
    ∃ K c : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ u i j, ‖O.invTI 0 u i j‖ ≤ K * Real.exp (-(c * pdist u 0)) := by
  obtain ⟨c, C, hc, hb⟩ := h
  obtain ⟨K, hK0, hK⟩ := rpow_exp_le (C := C) hc
  refine ⟨|C| * K, c / 2, by positivity, by positivity, fun u i j => ?_⟩
  have h1 := hb 0 u i j
  rw [Lib.LatticeSym.pdist_self', Lib.LatticeSym.pdist_comm' 0 u] at h1
  have ht : (0 : ℝ) ≤ pdist u 0 := Nat.cast_nonneg _
  have hp : 0 ≤ (1 + (pdist u 0 : ℝ)) ^ C := Real.rpow_nonneg (by linarith) C
  simp only [Nat.cast_zero, add_zero] at h1
  calc ‖O.invTI 0 u i j‖ ≤ C * (1 + (pdist u 0 : ℝ)) ^ C * Real.exp (-(c * pdist u 0)) := h1
    _ ≤ |C| * ((1 + (pdist u 0 : ℝ)) ^ C * Real.exp (-(c * pdist u 0))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hp (Real.exp_pos _).le)
    _ ≤ |C| * (K * Real.exp (-(c / 2 * pdist u 0))) := mul_le_mul_of_nonneg_left (hK _ ht) (abs_nonneg _)
    _ = _ := by ring

/-- **`z - S` is invertible off the numerical range** of a Hermitian `S`. -/
theorem isUnit_of_numRange {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} (hH : S.IsHermitian)
    {lo hi : ℝ} (hnr : ∀ v : ι → ℂ, lo * (∑ i, star (v i) * v i).re ≤ (∑ i, ∑ j, star (v i) * (S i j * v j)).re ∧
      (∑ i, ∑ j, star (v i) * (S i j * v j)).re ≤ hi * (∑ i, star (v i) * v i).re)
    {z : ℂ} (hz : ∀ x ∈ Set.Icc lo hi, (x : ℂ) ≠ z) : IsUnit (z • (1 : Matrix ι ι ℂ) - S) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hrow : ∀ i, ∑ j, S i j * v j = z * v i := by
    intro i
    have h1 := congrFun hv i
    have h2 : (z • (1 : Matrix ι ι ℂ) - S).mulVec v i = z * v i - ∑ j, S i j * v j := by
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h2, Pi.zero_apply] at h1
    exact (sub_eq_zero.1 h1).symm
  have hNv' : ∑ i, star (v i) * v i = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have hQ : ∑ i, ∑ j, star (v i) * (S i j * v j) = z * ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    rw [← hNv', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hrow i]; ring
  have hpos : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
      (Finset.single_le_sum (f := fun i => Complex.normSq (v i)) (fun i _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i))
  -- the form is real
  have hstar : star (∑ i, ∑ j, star (v i) * (S i j * v j)) = ∑ i, ∑ j, star (v i) * (S i j * v j) := by
    rw [star_sum]
    simp_rw [star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hH.apply]; ring
  rw [hQ, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm] at hstar
  have hzr : (starRingEnd ℂ) z = z := by
    have hne : ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact mul_right_cancel₀ hne hstar
  have him : z.im = 0 := by
    have := congrArg Complex.im hzr
    rw [Complex.conj_im] at this; linarith
  have hre := hnr v
  rw [hQ, hNv', Complex.re_mul_ofReal, Complex.ofReal_re] at hre
  have hlo : lo ≤ z.re := le_of_mul_le_mul_right (by linarith [hre.1]) hpos
  have hhi : z.re ≤ hi := le_of_mul_le_mul_right (by linarith [hre.2]) hpos
  exact hz z.re ⟨hlo, hhi⟩ (Complex.ext (by simp) (by simp [him]))

end YMFlow.M2.Proofs.CriticalField
