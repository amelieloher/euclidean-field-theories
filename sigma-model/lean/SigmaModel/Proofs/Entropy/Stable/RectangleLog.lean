module

public import SigmaModel.Statements.Entropy.Stable
import SigmaModel.Proofs.Entropy.Stable.LogBranch
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# The normalized logarithm on a rectangle

P2:L5263–5268. The rectangle is convex, hence simply connected.
The normalized branch is real on the imaginary segment by uniqueness.
-/

public section

open Set

namespace SigmaModel

theorem EntropyRectangleLog.proof : EntropyRectangleLog.Stmt := by
  intro δ hδ F U hF hnz hreal hpos
  have hU : IsOpen U := by
    change IsOpen ({z : ℂ | -1 < z.re} ∩
      ({z : ℂ | z.re < 3} ∩ {z : ℂ | |z.im| < 3 * δ}))
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hconv : Convex ℝ U := by
    convert ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 3)).inter
      ((convex_halfSpace_im_gt (-(3 * δ))).inter (convex_halfSpace_im_lt (3 * δ))) using 1
    ext z
    simp only [U, mem_ofPred_eq, mem_inter_iff, abs_lt]
    tauto
  have h0 : (0 : ℂ) ∈ U := by
    simp [U]
    positivity
  have hcontract := hconv.contractibleSpace ⟨0, h0⟩
  have hc : IsSimplyConnected U := by
    let : ContractibleSpace U := hcontract
    exact inferInstanceAs (SimplyConnectedSpace U)
  have hExp : Complex.exp (Real.log (F 0).re : ℂ) = F 0 := by
    rw [← Complex.ofReal_exp, Real.exp_log hpos]
    exact hreal.symm
  obtain ⟨G, hG, heG, hG0⟩ := EntropyLogBranch.exists_normalized hU hc hF hnz h0 hExp
  refine ⟨G, hG, heG, hG0, ?_⟩
  intro hseg
  let S := Icc (-δ) δ
  let J : ℝ → ℂ := fun y => y * Complex.I
  have hJ : Continuous J := by
    fun_prop
  have hJU : MapsTo J S U := by
    intro y hy
    have hy' : |y| ≤ δ := abs_le.mpr hy
    change -1 < (J y).re ∧ (J y).re < 3 ∧ |(J y).im| < 3 * δ
    simp only [J, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    exact ⟨by norm_num, by norm_num, by linarith⟩
  have hGc : ContinuousOn (G ∘ J) S := hG.continuousOn.comp hJ.continuousOn hJU
  have hFc : ContinuousOn (fun y => (F (J y)).re) S :=
    Complex.continuous_re.continuousOn.comp
      (hF.continuousOn.comp hJ.continuousOn hJU) (mapsTo_univ _ _)
  let H : ℝ → ℂ := fun y => Real.log (F (J y)).re
  have hp (y : ℝ) (hy : y ∈ S) : 0 < (F (J y)).re := (hseg y (abs_le.mpr hy)).2
  have hHc : ContinuousOn H S :=
    Complex.continuous_ofReal.continuousOn.comp
      (hFc.log fun y hy => (hp y hy).ne') (mapsTo_univ _ _)
  have heq : EqOn (Complex.exp ∘ (G ∘ J)) (Complex.exp ∘ H) S := by
    intro y hy
    change Complex.exp (G (J y)) = Complex.exp (Real.log (F (J y)).re : ℂ)
    rw [show Complex.exp (G (J y)) = F (J y) from heG (hJU hy),
      ← Complex.ofReal_exp, Real.exp_log (hp y hy)]
    exact (hseg y (abs_le.mpr hy)).1
  have hz : (0 : ℝ) ∈ S := ⟨by linarith, hδ.le⟩
  have hzEq : (G ∘ J) 0 = H 0 := by
    simpa [J, H] using hG0
  have h := EntropyLogBranch.eqOn_of_exp_eq isPreconnected_Icc hGc hHc heq hz hzEq
  intro y hy
  exact h (abs_le.mp hy)

end SigmaModel
