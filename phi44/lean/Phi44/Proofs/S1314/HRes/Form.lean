module

public import Phi44.Proofs.S1314.HRes.Graph
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The screened form in graph coordinates

The Hessian term splits into a constant matrix and the squared coordinate
weights. Each summand is an inner product of square-integrable functions.
-/

noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.HRes

variable {L : ℕ} [NeZero L]

public abbrev coeff (L : ℕ) (mass : ℝ) (i j : TorusSite L) : ℝ :=
  (-laplacian L + Matrix.diagonal (fun _ : TorusSite L => mass) :
    Matrix (TorusSite L) (TorusSite L) ℝ) i j

variable {μ : Measure (TorusField L)}

@[expose] public def pack (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain μ u Gu) : Ambient μ :=
  WithLp.toLp 2 <| Sum.elim (fun y => (hu y).1.1.toLp _)
    (Sum.elim (fun ij => ((hu ij.1).1.2.1 ij.2).toLp _) (fun y => (hu y).2.toLp _))

@[simp] public theorem pack_val (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain μ u Gu) (y : TorusSite L) :
    pack u Gu hu (valIndex y) = (hu y).1.1.toLp _ :=
  rfl

@[simp] public theorem pack_grad (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain μ u Gu) (y x : TorusSite L) :
    pack u Gu hu (gradIndex y x) = ((hu y).1.2.1 x).toLp _ :=
  rfl

@[simp] public theorem pack_weight (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : HVecDomain μ u Gu) (y : TorusSite L) :
    pack u Gu hu (weightIndex y) = (hu y).2.toLp _ :=
  rfl

/-- An integral of a sitewise inner product is a sum of scalar Hilbert inner products. -/
public theorem hres_l2InnerField {v w : TorusField L → TorusSite L → ℂ}
    (hv : ∀ i, MemLp (fun z => v z i) 2 μ) (hw : ∀ i, MemLp (fun z => w z i) 2 μ) :
    l2InnerField μ v w = ∑ i, inner ℂ ((hv i).toLp _) ((hw i).toLp _) := by
  rw [l2InnerField, integral_finsetSum]
  · simp only [hres_inner_toLp, l2Inner]
  · exact fun i _ => hres_pair_integrable (hv i) (hw i)

omit [NeZero L] in
public theorem hres_norm_sq (a : Scalar μ) :
    ‖a‖ ^ 2 = (∫⁻ z, ‖a z‖ₑ ^ 2 ∂μ).toReal := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
    L2.integral_inner_eq_sq_eLpNorm]
  simp only [RCLike.ofReal_re]
  congr 1
  apply lintegral_congr
  intro z
  exact ENNReal.rpow_natCast _ 2

private theorem hessian_split (mass g : ℝ) (v w : TorusField L → TorusSite L → ℂ)
    (z : TorusField L) :
    (∑ i, ∑ j, conj (v z i) * (gibbsHessian L mass g z i j : ℂ) * w z j) =
      (∑ i, ∑ j, (coeff L mass i j : ℂ) * (conj (v z i) * w z j)) +
      ∑ i, (3 * g : ℝ) * (conj ((z i : ℂ) * v z i) * ((z i : ℂ) * w z i)) := by
  classical
  have hh (i j : TorusSite L) : gibbsHessian L mass g z i j =
      coeff L mass i j + Matrix.diagonal (fun x => 3 * g * z x ^ 2) i j := by
    by_cases h : i = j
    · subst j
      simp only [gibbsHessian, coeff, Matrix.add_apply, Matrix.diagonal_apply_eq]
      ring
    · simp [gibbsHessian, coeff, Matrix.diagonal_apply_ne _ h]
  simp_rw [hh, Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq, Complex.ofReal_mul, Complex.ofReal_pow,
        map_mul, Complex.conj_ofReal, Complex.ofReal_ofNat]
      ring
    · intro j _ hj
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp

/-- All the mixed Hessian terms on the graph are integrable. -/
public theorem hres_hessian_integrable (mass g : ℝ)
    {v w : TorusField L → TorusSite L → ℂ} {Gv Gw}
    (hv : HVecDomain μ v Gv) (hw : HVecDomain μ w Gw) :
    Integrable (fun z => ∑ i, ∑ j, conj (v z i) * (gibbsHessian L mass g z i j : ℂ) * w z j) μ := by
  simp_rw [hessian_split]
  exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hres_pair_integrable (hv i).1.1 (hw j).1.1).const_mul _).add
      (integrable_finsetSum _ fun i _ => (hres_pair_integrable (hv i).2 (hw i).2).const_mul _)

/-- The three (L^2) blocks give the operator form in graph coordinates. -/
public theorem hres_hForm (mass g : ℝ)
    {v w : TorusField L → TorusSite L → ℂ} {Gv Gw}
    (hv : HVecDomain μ v Gv) (hw : HVecDomain μ w Gw) :
    hForm μ mass g v Gv w Gw =
      (∑ i, ∑ j, inner ℂ (pack v Gv hv (gradIndex i j)) (pack w Gw hw (gradIndex i j))) +
      (∑ i, ∑ j, (coeff L mass i j : ℂ) *
        inner ℂ (pack v Gv hv (valIndex i)) (pack w Gw hw (valIndex j))) +
      (3 * g : ℝ) * ∑ i, inner ℂ (pack v Gv hv (weightIndex i)) (pack w Gw hw (weightIndex i)) := by
  have h₁ (i j : TorusSite L) :
      Integrable (fun z => (coeff L mass i j : ℂ) * (conj (v z i) * w z j)) μ :=
    (hres_pair_integrable (hv i).1.1 (hw j).1.1).const_mul _
  have h₂ (i : TorusSite L) :
      Integrable (fun z => (3 * g : ℝ) * (conj ((z i : ℂ) * v z i) * ((z i : ℂ) * w z i))) μ :=
    (hres_pair_integrable (hv i).2 (hw i).2).const_mul _
  rw [hForm]
  simp_rw [hres_l2InnerField (fun x => (hv _).1.2.1 x) (fun x => (hw _).1.2.1 x),
    hessian_split, pack_grad, pack_val, pack_weight, hres_inner_toLp, l2Inner]
  rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h₁ i j)
    (integrable_finsetSum _ fun i _ => h₂ i), integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ => h₁ i j), integral_finsetSum _ (fun i _ => h₂ i)]
  simp_rw [integral_finsetSum _ (fun j _ => h₁ _ j), integral_const_mul, Finset.mul_sum]
  abel

end Phi44.Proofs.HRes
