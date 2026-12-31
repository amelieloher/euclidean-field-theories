module

public import YMFlow.M1.Proofs.Legendre.Pointwise
public import YMFlow.M1.Proofs.Legendre.Entry
public import YMFlow.M1.Proofs.Legendre.Fields
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Torus.Torus01

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace YMFlow.M1.Legendre

open YMFlow

local instance matMeasurableSpace : MeasurableSpace (Matrix Dir Dir ℂ) :=
  inferInstanceAs (MeasurableSpace (Dir → Dir → ℂ))

local instance matBorelSpace : BorelSpace (Matrix Dir Dir ℂ) :=
  inferInstanceAs (BorelSpace (Dir → Dir → ℂ))

local instance matSecondCountable : SecondCountableTopology (Matrix Dir Dir ℂ) :=
  inferInstanceAs (SecondCountableTopology (Dir → Dir → ℂ))

theorem measurable_projOf_hvec : Measurable fun k : Dir → ℝ => projOf (hvec k) := by
  have h : Continuous fun k : Dir → ℝ => hvec k := Lib.Misc.continuous_hvec
  unfold projOf
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, dotProduct, Pi.star_apply]
  refine Measurable.mul (Measurable.inv ?_) ?_
  · refine Finset.measurable_sum _ fun i _ => ?_
    exact (continuous_star.comp ((continuous_apply i).comp h)).measurable.mul
      ((continuous_apply i).comp h).measurable
  · exact ((continuous_apply a).comp h).measurable.mul
      (continuous_star.comp ((continuous_apply b).comp h)).measurable

theorem measurable_inv_of {α : Type*} [MeasurableSpace α] {A : α → Matrix Dir Dir ℂ}
    (hA : Measurable A) : Measurable fun x => (A x)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : Measurable fun x => (A x).det⁻¹ :=
    Measurable.inv ((continuous_id.matrix_det.measurable).comp hA)
  have h2 : Measurable fun x => (A x).adjugate :=
    (continuous_id.matrix_adjugate.measurable).comp hA
  exact h1.smul h2

theorem measurable_transInv {K : Kern} (hK : K.wnorm 0 ≠ ⊤) : Measurable K.transInv := by
  unfold Kern.transInv transInvMat
  have hs : Measurable K.symbolK := (Lib.Torus.continuous_symbolK hK).measurable
  refine Measurable.ite ?_ measurable_const ?_
  · exact (isClosed_eq Lib.Misc.continuous_hvec continuous_const).measurableSet
  · exact (measurable_inv_of (hs.add measurable_projOf_hvec)).sub measurable_projOf_hvec

theorem measurable_transInv_apply {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (i j : Dir) :
    Measurable fun k => K.transInv k i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_transInv hK))

end YMFlow.M1.Legendre
