module

public import SigmaModel.Proofs.Model.Trace.RowTrace
public import SigmaModel.Proofs.Bg.Oper.Powers.KernelPowers
public import SigmaModel.Statements.Excess.Replacement

/-! Row kernel and spectral sum identities for `CountHS` and `CountStripLaw`,
L7282–L7286 and L7295–L7302. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ExcessHilbertSchmidt

noncomputable section

abbrev Row (n w : ℕ) := Config (Fin w) n

theorem isProbabilityMeasure_rows {n : ℕ} (hn : 0 < n) (w : ℕ) :
    IsProbabilityMeasure (productUnif (Fin w) n) := by
  have := isProbabilityMeasure_sphUnif hn
  unfold productUnif
  infer_instance

theorem continuous_rowKernelReal {n w : ℕ} (β : ℝ) :
    Continuous (fun p : Row n w × Row n w => (rowTransferKernel β p).re) := by
  simp only [rowTransferKernel, Complex.ofReal_re]
  fun_prop

theorem rowKernelReal_pos {n w : ℕ} (β : ℝ) (p : Row n w × Row n w) :
    0 < (rowTransferKernel β p).re := by
  simp only [rowTransferKernel, Complex.ofReal_re]
  exact Real.exp_pos _

theorem ofReal_rowKernel {n w : ℕ} (β : ℝ) (p : Row n w × Row n w) :
    ((rowTransferKernel β p).re : ℂ) = rowTransferKernel β p := by
  simp only [rowTransferKernel, Complex.ofReal_re]

theorem continuous_rowKernel {n w : ℕ} (β : ℝ) :
    Continuous (rowTransferKernel (n := n) (w := w) β) := by
  simpa only [Function.comp_def, ofReal_rowKernel] using
    Complex.continuous_ofReal.comp (continuous_rowKernelReal (n := n) (w := w) β)

theorem ofReal_iteratedRowKernel {n w : ℕ} (β : ℝ) (j : ℕ) (p : Row n w × Row n w) :
    let ν := productUnif (Fin w) n
    ((Bg.kernelPow ν (rowTransferKernel β) j p).re : ℂ) =
      Bg.kernelPow ν (rowTransferKernel β) j p := by
  induction j generalizing p with
  | zero => simp [Bg.kernelPow]
  | succ j ih =>
    cases j with
    | zero => exact ofReal_rowKernel β p
    | succ j =>
      let ν := productUnif (Fin w) n
      change ((Bg.kernelComp ν (Bg.kernelPow ν (rowTransferKernel β) (j + 1))
        (rowTransferKernel β) p).re : ℂ) =
        Bg.kernelComp ν (Bg.kernelPow ν (rowTransferKernel β) (j + 1))
          (rowTransferKernel β) p
      have h (y : Row n w) :
          Bg.kernelPow ν (rowTransferKernel β) (j + 1) (p.1, y) *
              rowTransferKernel β (y, p.2) =
            ((Bg.kernelPow ν (rowTransferKernel β) (j + 1) (p.1, y)).re *
              (rowTransferKernel β (y, p.2)).re : ℝ) := by
        rw [Complex.ofReal_mul, ih, ofReal_rowKernel]
      simp only [Bg.kernelComp, h, integral_complex_ofReal, Complex.ofReal_re]

theorem continuous_kernel {n w : ℕ} {β : ℝ} [IsProbabilityMeasure (productUnif (Fin w) n)]
    (D : CountSpectrum n β w) {j : ℕ} (hj : 1 ≤ j) :
    Continuous (fun p : Row n w × Row n w => D.kernel j p.1 p.2) := by
  have h := Bg.TraceIteratedKernel.proof (Row n w) (productUnif (Fin w) n) _
    (continuous_rowKernel β) D.operator D.represents j hj
  exact (Complex.continuous_re.comp h.1).div_const _

theorem pow_apply_eigenvector {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (j : ℕ) (i : D.Index) :
    (D.operator ^ j) (D.basis i) = ((D.eigenvalue i ^ j : ℝ) : ℂ) • D.basis i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, (D.isEigenbasis i).2, map_smul, ih, smul_smul,
      ← Complex.ofReal_mul, pow_succ']

theorem summable_weight_pow {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    {m : ℕ} (hm : 2 ≤ m) : Summable (fun i => D.weight i ^ m) := by
  have h := D.summable_sq.div_const (‖D.operator‖ ^ 2)
  simp only [← div_pow] at h
  refine h.of_nonneg_of_le (fun i => pow_nonneg ?_ _) (fun i => ?_)
  · exact div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le
  · apply pow_le_pow_of_le_one (div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le)
      ((div_le_one D.norm_pos).2 (D.isEigenbasis i).1.2) hm

theorem tsum_weight_pow {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) {m : ℕ}
    (hm : 2 ≤ m) : (∑' i, D.weight i ^ m) = 1 + D.excited (m : ℝ) := by
  classical
  have h := (summable_weight_pow D hm).sum_add_tsum_compl (s := {D.top})
  rw [Finset.sum_singleton, CountSpectrum.weight, D.top_eq, div_self D.norm_pos.ne',
    one_pow] at h
  rw [show ((↑({D.top} : Finset D.Index) : Set D.Index)ᶜ) = {i | i ≠ D.top} by
    ext i
    simp] at h
  rw [CountSpectrum.excited]
  simp only [Real.rpow_natCast]
  exact h.symm

theorem partition_div_norm_pow {n w : ℕ} {β : ℝ} (hn : 3 ≤ n) (hβ : 0 < β)
    [NeZero w] (hw : 3 ≤ w) (D : CountSpectrum n β w) (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    partitionFn β m w n / ‖D.operator‖ ^ m = 1 + D.excited (m : ℝ) := by
  have h := ((RowTrace.proof n hn β hβ w hw).2 D.operator D.represents).2.2.2
    D.Index D.basis D.eigenvalue D.isEigenbasis
  have hdiag (i : D.Index) :
      ⟪D.basis i, (D.operator ^ m) (D.basis i)⟫_ℂ = ((D.eigenvalue i ^ m : ℝ) : ℂ) := by
    rw [pow_apply_eigenvector, inner_smul_right, inner_self_eq_norm_sq_to_K,
      D.basis.orthonormal.norm_eq_one i]
    simp
  have hz := (h.2 m hm).2
  simp only [Bg.traceInBasis, hdiag, ← Complex.ofReal_tsum, Complex.ofReal_inj] at hz
  rw [← hz, ← tsum_div_const]
  simpa only [CountSpectrum.weight, div_pow] using tsum_weight_pow D (by omega : 2 ≤ m)

end

end SigmaModel.ExcessHilbertSchmidt
