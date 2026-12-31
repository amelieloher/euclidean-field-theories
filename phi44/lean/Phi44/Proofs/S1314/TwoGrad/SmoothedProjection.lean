module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.ConditionalMatrix
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.FieldPairing

/-!
# Projection of the smoothed profile

For the first term at line 5311, the block sum and its transpose
give the Gram defect. The remaining error is the discrepancy
between one and two conditionings of the test.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

private theorem field_sq_congr {I X : Type*} [Fintype X] {μ : Measure (I → ℝ)}
    {u v : (I → ℝ) → X → ℂ} (h : ∀ i, (fun φ => u φ i) =ᵐ[μ] fun φ => v φ i) :
    sqNormField μ u = sqNormField μ v := by
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with φ hφ
  exact Finset.sum_congr rfl fun x _ => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (hφ x)

private theorem transpose_mulVec_fields {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : Matrix Y X ℝ) (B : Matrix Z Y ℝ) (u : Z → ℂ) (i : Y) :
    (∑ x, (A i x : ℂ) * ∑ z, (((B * A) z x : ℝ) : ℂ) * u z) =
      ∑ y, (((A * Aᵀ) i y : ℝ) : ℂ) * ∑ z, (B z y : ℂ) * u z := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ z, ∑ x, ∑ y, (A i x : ℂ) * ((B z y : ℂ) * A y x * u z) := Finset.sum_comm
    _ = ∑ z, ∑ y, ∑ x, (A i x : ℂ) * ((B z y : ℂ) * A y x * u z) :=
      Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ x, (A i x : ℂ) * ((B z y : ℂ) * A y x * u z) := Finset.sum_comm
    _ = _ := by
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun x _ => by ring

/-- The smoothed block projection error, in terms of the Gram
defect and the norm of the discrepancy in the conditioned tests. -/
public theorem smoothed_projection_sq_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1)
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (A : Matrix Y X ℝ) (B : Matrix Z Y ℝ),
      A * Aᵀ ≤ 1 → B * Bᵀ ≤ 1 →
      ∀ δ : ℝ, ‖A * Aᵀ - 1‖ ≤ δ →
      ∀ (θ : TorusField (C.extSide e) → Z → ℂ) (v : TorusField (C.extSide (e + d)) → Z → ℂ),
        (∀ z, MemLp (fun φ => θ φ z) 2 μ) → (∀ z, MemLp (fun φ => v φ z) 2 ν) →
        let Pθ := C.condExpUpField e d he θ
        let V (φ : TorusField (C.extSide e)) (x : X) := ∑ z, ((B * A) z x : ℂ) * θ φ z
        let P := C.condExpUpField e d he (fun φ y => ∑ x, (A y x : ℂ) * V φ x)
        let W (φ : TorusField (C.extSide (e + d))) (y : Y) := ∑ z, (B z y : ℂ) * v φ z
        (sqNormField ν (P - W)).toReal ≤
          2 * δ ^ 2 * (sqNormField μ θ).toReal + 2 * (sqNormField ν (Pθ - v)).toReal := by
  intro C μ ν A B hA hB δ hδ θ v hθ hv Pθ V P W
  let G := A * Aᵀ
  let BQ (φ : TorusField (C.extSide (e + d))) (y : Y) := ∑ z, (B z y : ℂ) * Pθ φ z
  let E (φ : TorusField (C.extSide (e + d))) (y : Y) := ∑ x, ((G - 1) y x : ℂ) * BQ φ x
  let F (φ : TorusField (C.extSide (e + d))) (y : Y) := ∑ z, (B z y : ℂ) * (Pθ - v) φ z
  have hQm := condExpUpField_l2 hD hCons b Q M mass g hg e d he θ hθ
  have hBt : ‖Bᵀ‖ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using real_matrix_norm_le_one B hB
  have hBQ := field_matrix_norm_le Bᵀ Pθ hQm.1 hBt
  have hE := field_matrix_norm_le (G - 1) BQ hBQ.1 hδ
  have hF := field_matrix_norm_le Bᵀ (Pθ - v) (fun z => (hQm.1 z).sub (hv z)) hBt
  have hP (y : Y) : (fun φ => P φ y) =ᵐ[ν] fun φ => ∑ x, (G y x : ℂ) * BQ φ x := by
    have hc (φ : TorusField (C.extSide e)) :
        (∑ x, (A y x : ℂ) * V φ x) =
          ∑ z, ((G * Bᵀ) y z : ℂ) * θ φ z := by
      change (∑ x, (A y x : ℂ) * (∑ z, ((B * A) z x : ℂ) * θ φ z)) = _
      rw [transpose_mulVec_fields A B (θ φ) y]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_congr rfl fun x _ => by
        change (∑ i, (A y i : ℂ) * (A x i : ℂ) * ((B z x : ℂ) * θ φ z)) = _
        rw [show (G y x : ℂ) = ∑ i, (A y i : ℂ) * (A x i : ℂ) by
          simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul],
          Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
    have hPeq : (fun φ => P φ y) = fun φ =>
        C.condExpUp e d he (fun ψ => ∑ z, ((G * Bᵀ) y z : ℂ) * θ ψ z) φ :=
      funext fun _ => congrFun (congrArg (C.condExpUp e d he) (funext hc)) _
    rw [hPeq]
    filter_upwards [backward_matrix_ae hD hCons b Q M mass g hg e d he (G * Bᵀ) θ hθ y] with φ hφ
    refine hφ.trans ?_
    simp only [BQ, Pθ, ObservationChain.condExpUpField, Matrix.mul_apply, Matrix.transpose_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have hSplit (y : Y) : (fun φ => (P - W) φ y) =ᵐ[ν] fun φ => E φ y + F φ y := by
    filter_upwards [hP y] with φ hφ
    change P φ y - W φ y = E φ y + F φ y
    rw [hφ]
    have hOne : ∑ x, ((1 : Matrix Y Y ℝ) y x : ℂ) * BQ φ x = BQ φ y := by
      classical
      simp [Matrix.one_apply, apply_ite, ite_mul]
    simp only [E, F, Matrix.sub_apply, Complex.ofReal_sub, sub_mul, mul_sub, Finset.sum_sub_distrib,
      Pi.sub_apply, hOne]
    change _ = _ - BQ φ y + (BQ φ y - W φ y)
    ring
  have hBQ' : (sqNormField ν BQ).toReal ≤ 1 ^ 2 * (sqNormField ν Pθ).toReal := hBQ.2
  have hF' : (sqNormField ν F).toReal ≤ 1 ^ 2 * (sqNormField ν (Pθ - v)).toReal := hF.2
  have eN : (sqNormField ν E).toReal ≤ δ ^ 2 * (sqNormField μ θ).toReal := hE.2.trans
    (mul_le_mul_of_nonneg_left ((by simpa only [one_pow,one_mul] using hBQ' :
      (sqNormField ν BQ).toReal ≤ (sqNormField ν Pθ).toReal).trans hQm.2) (sq_nonneg _))
  have fN : (sqNormField ν F).toReal ≤ (sqNormField ν (Pθ - v)).toReal := by simpa only [one_pow,one_mul] using hF'
  have hEN : 2 * sqNormField ν E ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (sqNormField_ne_top hE.1)
  have hFN : 2 * sqNormField ν F ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (sqNormField_ne_top hF.1)
  have hsum := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hEN,hFN⟩) (sqNormField_add_le E F hE.1 hF.1)
  rw [ENNReal.toReal_add hEN hFN, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hsum
  rw [field_sq_congr hSplit]
  linarith only [hsum,eN,fN]

end Phi44.Proofs.TwoGrad
