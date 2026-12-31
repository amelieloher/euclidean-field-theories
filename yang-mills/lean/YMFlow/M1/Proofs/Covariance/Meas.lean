module

public import YMFlow.M1.Proofs.Covariance.Orth
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus08

/-!
# Covariance: measurability of the transverse inverse of the symbol
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow MeasureTheory
open scoped Matrix

theorem continuous_hvec : Continuous fun k : Dir → ℝ => hvec k := by
  refine continuous_pi fun i => ?_
  unfold hvec
  fun_prop

theorem continuous_fourierField_finsupp (g : Link ℤ →₀ ℝ) (i : Dir) :
    Continuous fun k : Dir → ℝ => fourierField ⇑g k i := by
  have : ∀ k : Dir → ℝ, fourierField ⇑g k i = ∑ x ∈ g.support.image Prod.fst,
      (g (x, i) : ℂ) * star (ewave k x) := fun k => by
    refine fourierField_eq_sum _ _ ?_ k i
    intro x j hx
    by_contra hne
    exact hx (Finset.mem_image.2 ⟨(x, j), Finsupp.mem_support_iff.2 hne, rfl⟩)
  simp only [this]
  refine continuous_finsetSum _ fun x _ => ?_
  have := Lib.Misc.continuous_wave x
  fun_prop

/-- The inverse of a complex `4 × 4` array, as a function of the array. -/
def invArr (A : Dir → Dir → ℂ) : Dir → Dir → ℂ := fun i j => ((Matrix.of A)⁻¹) i j

theorem measurable_invArr : Measurable invArr := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have h1 : ∀ A : Dir → Dir → ℂ, invArr A i j = (Matrix.of A).det⁻¹ * (Matrix.of A).adjugate i j := by
    intro A
    simp only [invArr, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [h1]
  have hc : Continuous fun A : Dir → Dir → ℂ => Matrix.of A := continuous_id
  have hdet : Continuous fun A : Dir → Dir → ℂ => (Matrix.of A).det := hc.matrix_det
  have hadj : Continuous fun A : Dir → Dir → ℂ => (Matrix.of A).adjugate i j := by
    have := hc.matrix_adjugate
    exact (continuous_apply j).comp ((continuous_apply i).comp this)
  exact hdet.measurable.inv.mul hadj.measurable

theorem continuous_hsq : Continuous fun k : Dir → ℝ => hsq k := by
  unfold hsq
  refine continuous_finsetSum _ fun i _ => ?_
  exact Complex.continuous_normSq.comp ((continuous_apply i).comp continuous_hvec)

theorem projOf_entry (k : Dir → ℝ) (i j : Dir) :
    projOf (hvec k) i j = ((hsq k : ℂ))⁻¹ * (hvec k i * star (hvec k j)) := by
  simp [projOf, Lib.Misc.hsq_dot, Matrix.vecMulVec_apply]

theorem measurable_projOf_entry (i j : Dir) : Measurable fun k : Dir → ℝ => projOf (hvec k) i j := by
  simp only [projOf_entry]
  have h1 : Continuous fun k : Dir → ℝ => ((hsq k : ℝ) : ℂ) := Complex.continuous_ofReal.comp continuous_hsq
  have h2 : Continuous fun k : Dir → ℝ => hvec k i := (continuous_apply i).comp continuous_hvec
  have h3 : Continuous fun k : Dir → ℝ => hvec k j := (continuous_apply j).comp continuous_hvec
  exact h1.measurable.inv.mul (h2.mul h3.star).measurable

theorem measurable_transInv_entry {Y : Kern} {R : ℝ} (hY : Lib.Torus.RowB Y R) (i j : Dir) :
    Measurable fun k : Dir → ℝ => (Y.transInv k) i j := by
  have hN : Measurable fun k : Dir → ℝ =>
      fun a b : Dir => (Y.symbolK k + projOf (hvec k)) a b := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.add_apply]
    exact (Lib.Torus.continuous_symbolK_entry hY a b).measurable.add (measurable_projOf_entry a b)
  have hinv : Measurable fun k : Dir → ℝ =>
      invArr (fun a b : Dir => (Y.symbolK k + projOf (hvec k)) a b) i j :=
    measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_invArr.comp hN) i) j
  have h1 : ∀ k : Dir → ℝ, (Y.transInv k) i j =
      if hvec k = 0 then 0 else
        (invArr (fun a b : Dir => (Y.symbolK k + projOf (hvec k)) a b) i j - projOf (hvec k) i j) := by
    intro k
    unfold Kern.transInv transInvMat
    split_ifs with h
    · rfl
    · simp only [Matrix.sub_apply, invArr]
      rfl
  simp only [h1]
  have hset : MeasurableSet {k : Dir → ℝ | hvec k = 0} :=
    (isClosed_eq continuous_hvec continuous_const).measurableSet
  exact Measurable.ite hset measurable_const (hinv.sub (measurable_projOf_entry i j))

end YMFlow.M1.Covariance
