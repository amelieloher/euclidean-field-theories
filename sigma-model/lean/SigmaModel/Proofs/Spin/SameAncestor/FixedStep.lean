module

public import SigmaModel.Proofs.Spin.SameAncestor.LeadingComparison
public import SigmaModel.Proofs.Spin.SameAncestor.LeadingBound

/-! L3717–L3738: the signed common-centre estimate at one level of a
compatible free tower, using the realized chart and its transferred moments. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory ObsTrace SpinContraction SpinSource ObsFold
open scoped ENNReal NNReal Matrix

/-- The restored leading form is bounded in terms of the common defect,
and replacing the auxiliary period by the actual period costs only the
exponentially small tails. -/
theorem leading_form {n i j : ℕ} (T : TraceTower) [NeZero T.L]
    (X : TorusChain) (hX : X.IsCompatible T.grid j) (hi : i < j)
    (b c R : ℝ) (hc : 0 < c) (hR : 0 < R) (_hb : 1 < b)
    (hr : T.L ≤ spinRadius 1 b) (hLong : (X.per (0+i)).Long (2*(spinRadius 1 b : ℝ)))
    (o : Lattice) (Y : spinWindow o (spinRadius 1 b)) (hY : Y.1 = o)
    (u : Lattice →₀ ℝ) (hu : u.sum (fun _ a => |a|) ≤ 1)
    (hp : ∀ x ∈ u.support, StarLe c o (T.row 0 i x) R)
    (D : SpinAuxiliary T.L (spinRadius 1 b) n)
    (hCov : D.ops.cov = foldKernel ((spinAux T.L (spinRadius 1 b)).per 0).lift
      ((spinAux T.L (spinRadius 1 b)).per 0).proj (T.C i))
    (htail : 2*Real.exp (-T.a*(spinRadius 1 b : ℝ))*T.M*(1+2*R)^2+
      2*T.M*(1+3*R)*(R*Real.exp (-c*((spinRadius 1 b : ℝ)/10))) ≤ spinNoise b^3) :
    let δ := spinCommonDelta T.grid T.C c i o u
    let q := fun v => u.sum (fun x a => a*pushRow
      (fun y : spinWindow o (spinRadius 1 b) => inputLabel (T.grid i) o y.1)
      (spinSharp Y (spinRadius 1 b) (T.row 0 i x)) v)
    let lead := ((n : ℝ)-1)*spinNoise b^2*(∑ x, ∑ y, q x*D.ops.cov x y*q y)
    1 ≤ n →
    |lead| ≤ ((n : ℝ)-1)*T.M*(3+2*R)^2*spinNoise b^2*δ^2 ∧
    |lead-((n : ℝ)-1)*spinNoise b^2*
      (u.sum (fun x a => u.sum (fun y b => a*b*spinPeriodCov (X.per 0) T.grid T.C i x y)))|
      ≤ ((n : ℝ)-1)*spinNoise b^5 := by
  intro δ q lead hn
  have hn' : 0 ≤ (n : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  let P := (spinAux T.L (spinRadius 1 b)).per 0
  have hK (x y) : |D.ops.cov x y| ≤ T.M := by
    rw [hCov]
    have H := folded_covariance_row P T.rate_pos.le (T.C i) (T.cov i) x
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg T.rate_pos.le (DriftHighPrediction.dist_nonneg _ _ _)))).trans
      ((Finset.single_le_sum (fun z _ => by positivity) (Finset.mem_univ y)).trans H)
  have H := signed_aux_leading_bound hc.le hR.le u hu hp
    (fun x _ => T.chain_mass 0 i x) Y hY (spinRadius 1 b)
    (fun y => inputLabel (T.grid i) o y.1) D.ops.cov T.M T.cov_pos.le hK
  constructor
  · rw [show lead = ((n : ℝ)-1)*spinNoise b^2*(∑ x, ∑ y, q x*D.ops.cov x y*q y) from rfl,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ)-1)*spinNoise b^2)]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)
  · have H' := signed_leading_comparison T X hX hi hr hLong o Y hY hc hR.le
      u.support u hu hp (fun x _ => T.chain_mass 0 i x)
    dsimp only at H'
    have H'' : |(∑ x, ∑ y, q x*D.ops.cov x y*q y) -
      (u.sum (fun x a => u.sum (fun y b => a*b*spinPeriodCov (X.per 0) T.grid T.C i x y)))| ≤
      spinNoise b^3 := by
      rw [hCov]
      exact H'.trans htail
    dsimp only [lead]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ)-1)*spinNoise b^2)]
    exact (mul_le_mul_of_nonneg_left H'' (by positivity)).trans_eq (by ring)

end SigmaModel.SpinSameAncestor
