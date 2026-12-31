module

public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bilinearity of the corrector energy

The Hessian term only requires the square-integrable components
and the square-integrable coordinate-weighted components in the
form domain. In particular every integral in the form is
an integral of an absolutely integrable function.
-/

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
variable {u v w : TorusField L → TorusSite L → ℂ}
variable {U V W : TorusSite L → TorusField L → TorusSite L → ℂ}

omit [NeZero L] in
private theorem integrable_pair {u v : TorusField L → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun φ => conj (u φ) * v φ) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply']

omit [NeZero L] in
private theorem hessian_product (mass g : ℝ) (φ : TorusField L) (u v : TorusSite L → ℂ)
    (x y : TorusSite L) :
    conj (u x) * (gibbsHessian L mass g φ x y : ℂ) * v y =
      (-laplacian L x y + (if x = y then mass else 0) : ℝ) *
        (conj (u x) * v y) +
      (if x = y then (3 * g : ℝ) * (conj ((φ x : ℂ) * u x) * ((φ x : ℂ) * v x)) else 0) := by
  by_cases h : x = y
  · subst y
    simp [gibbsHessian, Complex.ofReal_add]
    ring
  · simp [gibbsHessian, h]
    ring

private theorem integrable_hessian (mass g : ℝ) (hu : HVecDomain μ u U) (hv : HVecDomain μ v V) :
    Integrable (fun φ => ∑ x, ∑ y,
      conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * v φ y) μ := by
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro y _
  simp_rw [hessian_product]
  apply Integrable.add ((integrable_pair (hu x).1.1 (hv y).1.1).const_mul _)
  split
  · exact (integrable_pair (hu x).2 (hv x).2).const_mul _
  · exact integrable_zero _ _ _

/-- Linear combinations stay in the same form domain. -/
public theorem hVecDomain_lincomb (hu : HVecDomain μ u U) (hv : HVecDomain μ v V) (a b : ℂ) :
    HVecDomain μ (fun φ x => a * u φ x + b * v φ x)
      (fun x φ y => a * U x φ y + b * V x φ y) := by
  intro x
  refine ⟨weakGrad_lincomb (hu x).1 (hv x).1 a b, ?_⟩
  have hh (φ : TorusField L) : (φ x : ℂ) * (a * u φ x + b * v φ x) =
      a * ((φ x : ℂ) * u φ x) + b * ((φ x : ℂ) * v φ x) := by ring
  simp_rw [hh]
  exact ((hu x).2.const_mul a).add ((hv x).2.const_mul b)

/-- Conjugate symmetry of the spin vector pairing. -/
public theorem spin_pair_swap (u v : TorusField L → TorusSite L → ℂ) :
    l2InnerField μ u v = conj (l2InnerField μ v u) := by
  unfold l2InnerField
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun φ => by simp [mul_comm]

/-- The corrector form is Hermitian. -/
public theorem hForm_swap (mass g : ℝ) :
    hForm μ mass g u U v V = conj (hForm μ mass g v V u U) := by
  unfold hForm
  simp only [map_add, map_sum, ← integral_conj]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => spin_pair_swap (U x) (V x)
  · apply integral_congr_ae
    exact ae_of_all _ fun φ => by
      change (∑ x, ∑ y, conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * v φ y) =
        ∑ y, ∑ x, conj (conj (v φ y) * (gibbsHessian L mass g φ y x : ℂ) * u φ x)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, gibbsHessian_symm mass g φ x y]
      ring

/-- The corrector form is linear on its second argument. -/
public theorem hForm_lincomb (mass g : ℝ) (hu : HVecDomain μ u U)
    (hv : HVecDomain μ v V) (hw : HVecDomain μ w W) (a b : ℂ) :
    hForm μ mass g u U (fun φ x => a * v φ x + b * w φ x)
      (fun x φ y => a * V x φ y + b * W x φ y) =
        a * hForm μ mass g u U v V + b * hForm μ mass g u U w W := by
  unfold hForm
  simp_rw [fun x => l2InnerField_lincomb (hu x).1.2.1 (hv x).1.2.1 (hw x).1.2.1 a b]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hi (φ : TorusField L) (x y : TorusSite L) :
      conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * (a * v φ y + b * w φ y) =
        a * (conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * v φ y) +
        b * (conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * w φ y) := by ring
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [integral_add ((integrable_hessian mass g hu hv).const_mul a)
    ((integrable_hessian mass g hu hw).const_mul b), integral_const_mul, integral_const_mul]
  ring

end Phi44.Proofs.TwoGrad
