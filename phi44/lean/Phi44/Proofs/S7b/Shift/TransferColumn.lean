module

public import Phi44.Proofs.S7b.Shift.Source
public import Phi44.Proofs.S7b.Shift.Resolvent
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-! The inverse bound on a transfer column with constant datum (paper line 1588). -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The order-one inverse estimate applied to the block column gives
exponentially localized (L^p) transfer entries. -/
theorem shift_transfer_column_lp (hb : Odd b) (hclassical : HSInverse.OfClassical.Stmt)
    {W : TorusField (b * n) → ℝ}
    {J : TorusField (b * n) → TorusSite (b * n) → TorusSite n → ℝ}
    (hJ : IsTransferMatrix W (blockAvg b n)ᵀ J)
    {c : ℝ} (hc : 0 < c) (hW : HasPolyHigherDerivs W) (hess : HessianGE c W)
    {p : ℝ≥0∞} (hp : p ≠ 0) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hinv : ∀ F U : TorusField (b * n) → (Fin 1 → TorusSite (b * n)) → ℝ,
      (∀ I, MemLp (fun z => F z I) 2 (gibbsLaw W)) →
      (∀ I, MemLp (fun z => F z I) p (gibbsLaw W)) →
      IsHSInverse W F U → ∀ I : Fin 1 → TorusSite (b * n),
        eLpNorm (fun z => U z I) p (gibbsLaw W) ≤ ENNReal.ofReal C *
          ∑ I' : Fin 1 → TorusSite (b * n), ENNReal.ofReal
            (Real.exp (-r * ∑ j, torusDist (I j) (I' j))) *
            eLpNorm (fun z => F z I') p (gibbsLaw W))
    (x : TorusSite (b * n)) (y : TorusSite n) :
    MemLp (fun z => J z x y) p (gibbsLaw W) ∧
      lpNorm (fun z => J z x y) p (gibbsLaw W) ≤
        C * (Real.exp (r * b) * b) * shiftKernel r x (scaleSite b y) := by
  let T := blockAvg b n
  let := (hclassical (TorusSite (b * n)) W c hc hW hess).1.isProbabilityMeasure
  have heq := shift_transfer_inverse hclassical hJ hc hW hess y
  have hi := hinv (fun _ I => T y (I 0)) (fun z I => J z (I 0) y)
    (fun _ => memLp_const _) (fun _ => memLp_const _) heq
  have hmem : MemLp (fun z => J z x y) p (gibbsLaw W) := by
    rw [memLp_iff]
    exact (hi (fun _ => x)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr (fun I _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (memLp_const (T y (I 0)) (p := p) (μ := gibbsLaw W)).eLpNorm_lt_top)))
  refine ⟨hmem, (shift_inverse_norm_real hC (fun _ i => T y i)
    (fun z i => J z i y) (fun _ => memLp_const _) hi x).trans ?_⟩
  have hT (i) : lpNorm (fun _ : TorusField (b * n) => T y i) p (gibbsLaw W) = T y i := by
    rw [lpNorm_const hp (MeasureTheory.IsProbabilityMeasure.ne_zero _)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one, Real.norm_eq_abs]
    exact abs_of_nonneg (blockAvg_nonneg b n y i)
  simp only [hT]
  have hrow : ∑ i, T y i = (b : ℝ) := by
    have hh := congrFun (blockAvg_const
      (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave) b n hb) y
    simpa only [Matrix.mulVec, dotProduct, mul_one, T] using hh
  calc
    _ ≤ C * ∑ i, (Real.exp (r * b) * shiftKernel r x (scaleSite b y)) * T y i := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.sum_le_sum
      intro i _
      by_cases h : inBlock b y i
      · apply mul_le_mul_of_nonneg_right _ (blockAvg_nonneg b n y i)
        unfold shiftKernel
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdist := (coercive_dist_triangle x i (scaleSite b y)).trans
          (add_le_add_right (coercive_block_radius y i h) _)
        nlinarith only [mul_le_mul_of_nonneg_left hdist hr]
      · simp only [T, blockAvg, Matrix.of_apply, h, ite_false, mul_zero, le_refl]
    _ = _ := by rw [← Finset.mul_sum, hrow]; ring

end Phi44.Proofs
