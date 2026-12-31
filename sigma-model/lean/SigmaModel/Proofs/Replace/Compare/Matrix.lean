module

public import SigmaModel.Statements.Replace.Spread
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Quadratic form identities for P2:L1299–1309. -/

public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel.Replace.Compare

noncomputable section

variable {R : ℕ} [NeZero R]

/-- Pairing of a vector field with a scalar matrix acting on another field. -/
@[expose] def matrixPair (K : Matrix (Site R R) (Site R R) ℝ)
    (z v : Site R R → Amb 3) : ℝ :=
  ∑ x, ∑ y, K x y * inner ℝ (z x) (v y)

theorem matrixPair_symm {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : K.transpose = K) (z v : Site R R → Amb 3) :
    matrixPair K z v = matrixPair K v z := by
  unfold matrixPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [real_inner_comm (z y) (v x)]
  congr 1
  exact congrFun (congrFun hK x) y

theorem matrixPair_sub_right (K : Matrix (Site R R) (Site R R) ℝ)
    (z v w : Site R R → Amb 3) :
    matrixPair K z (v-w) = matrixPair K z v - matrixPair K z w := by
  simp [matrixPair, inner_sub_right, mul_sub, Finset.sum_sub_distrib]

theorem matrixPair_sub_matrix (K L : Matrix (Site R R) (Site R R) ℝ)
    (z v : Site R R → Amb 3) :
    matrixPair (K-L) z v = matrixPair K z v - matrixPair L z v := by
  simp [matrixPair, sub_mul, Finset.sum_sub_distrib]

theorem matrixPair_smul_matrix (c : ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (z v : Site R R → Amb 3) :
    matrixPair (c • K) z v = c * matrixPair K z v := by
  simp [matrixPair, Finset.mul_sum, mul_assoc]

theorem sum_gradKer_smul (v : Site R R → Amb 3) (e : Bond R) :
    ∑ x, gradKer (step R R) e x • v x = diff v e := by
  classical
  simp [gradKer, diff, Bond.tip, sub_smul, Finset.sum_sub_distrib, ite_smul]

theorem lapMatrix_transpose : (lapMatrix R).transpose = lapMatrix R := by
  ext x y
  simp [lapMatrix, mul_comm]

theorem matrixPair_lapMatrix (z v : Site R R → Amb 3) :
    matrixPair (lapMatrix R) z v = ∑ e : Bond R, inner ℝ (diff z e) (diff v e) := by
  unfold matrixPair
  simp only [lapMatrix, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Site R R)))
    (t := (Finset.univ : Finset (Bond R)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_gradKer_smul z e, ← sum_gradKer_smul v e]
  simp only [sum_inner, inner_sum, real_inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem matrixPair_ge_dirichlet {c C rate : ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : IsQuadratic c C rate K) (z : Site R R → Amb 3) :
    2*c * (∑ e : Bond R, ‖diff z e‖^2) ≤ matrixPair K z z := by
  let f (i : Fin 3) (x : Site R R) : ℝ := (z x) i
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    hK.2.2.1 (f i))
  convert h using 1
  · simp only [dirichlet, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, diff, PiLp.sub_apply, f]
    rw [Finset.sum_comm]
  · simp only [quadratic, matrixPair, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, f, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Site R R)))
      (t := (Finset.univ : Finset (Fin 3)))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    ring

theorem matrixPair_eq_differences {K : Matrix (Site R R) (Site R R) ℝ}
    (hsym : K.transpose = K) (hzero : ∀ x, ∑ y, K x y = 0)
    (z v : Site R R → Amb 3) :
    matrixPair K z v =
      -(∑ x, ∑ y, K x y * inner ℝ (z x-z y) (v x-v y))/2 := by
  have hsym' (x y : Site R R) : K y x = K x y := congrFun (congrFun hsym x) y
  have hr : (∑ x, ∑ y, K x y * inner ℝ (z x) (v x)) = 0 := by
    simp_rw [← Finset.sum_mul, hzero, zero_mul, Finset.sum_const_zero]
  have hc : (∑ x, ∑ y, K x y * inner ℝ (z y) (v y)) = 0 := by
    rw [Finset.sum_comm]
    simpa only [hsym'] using hr
  have hcross : (∑ x, ∑ y, K x y * inner ℝ (z y) (v x)) = matrixPair K z v := by
    rw [Finset.sum_comm]
    simp only [hsym', matrixPair]
  simp only [inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  rw [hr, hc, hcross]
  simp only [matrixPair]
  ring

private theorem differentiable_pair (x y : Site R R) :
    Differentiable ℝ (fun w : Site R R → Amb 3 => inner ℝ (w x) (w y)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb 3) x).differentiable.inner ℝ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb 3) y).differentiable

theorem differentiable_matrixEnergy (K : Matrix (Site R R) (Site R R) ℝ) :
    Differentiable ℝ (matrixEnergy K) := by
  unfold matrixEnergy
  simp only [div_eq_mul_inv]
  apply Differentiable.mul_const
  apply Differentiable.fun_sum
  intro x hx
  apply Differentiable.fun_sum
  intro y hy
  exact (differentiable_pair x y).const_mul _

theorem fderiv_matrixEnergy {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : K.transpose = K) (v z : Site R R → Amb 3) :
    fderiv ℝ (matrixEnergy K) v z = matrixPair K z v := by
  have hsym' (x y : Site R R) : K y x = K x y := congrFun (congrFun hK x) y
  have hlin (x y : Site R R) :
      fderiv ℝ (fun w : Site R R → Amb 3 => inner ℝ (w x) (w y)) v z =
      inner ℝ (z x) (v y) + inner ℝ (v x) (z y) := by
    have hx : DifferentiableAt ℝ (fun w : Site R R → Amb 3 => w x) v :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb 3) x).differentiableAt
    have hy : DifferentiableAt ℝ (fun w : Site R R → Amb 3 => w y) v :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb 3) y).differentiableAt
    rw [fderiv_inner_apply ℝ hx hy]
    let X : (Site R R → Amb 3) →L[ℝ] Amb 3 := ContinuousLinearMap.proj x
    let Y : (Site R R → Amb 3) →L[ℝ] Amb 3 := ContinuousLinearMap.proj y
    change inner ℝ (v x) (fderiv ℝ Y v z) + inner ℝ (fderiv ℝ X v z) (v y) = _
    rw [X.fderiv, Y.fderiv, add_comm]
    rfl
  have hcross : (∑ x, ∑ y, K x y * inner ℝ (v x) (z y)) = matrixPair K z v := by
    rw [Finset.sum_comm]
    simp only [hsym', matrixPair, real_inner_comm (v _) (z _)]
  let A (x y : Site R R) (w : Site R R → Amb 3) := K x y * inner ℝ (w x) (w y)
  have ha (x y : Site R R) : Differentiable ℝ (A x y) :=
    (differentiable_pair x y).const_mul _
  have hb (x : Site R R) : Differentiable ℝ (fun w => ∑ y, A x y w) :=
    Differentiable.fun_sum fun y _ => ha x y
  have hc : Differentiable ℝ (fun w => ∑ x, ∑ y, A x y w) :=
    Differentiable.fun_sum fun x _ => hb x
  unfold matrixEnergy
  rw [show (fun w : Site R R → Amb 3 => (∑ x, ∑ y, K x y * inner ℝ (w x) (w y))/2) =
    (fun w => (1/2:ℝ) * ∑ x, ∑ y, A x y w) by
      funext w; unfold A; ring]
  rw [fderiv_const_mul hc.differentiableAt]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_fun_sum (A := fun x w => ∑ y, A x y w) (fun x _ => (hb x).differentiableAt)]
  simp only [sum_apply]
  have happly (x : Site R R) :
      fderiv ℝ (fun w => ∑ y, A x y w) v z = ∑ y, fderiv ℝ (A x y) v z := by
    rw [fderiv_fun_sum (fun y _ => (ha x y).differentiableAt)]
    simp
  simp_rw [happly]
  have hterm (x y : Site R R) :
      fderiv ℝ (A x y) v z = K x y * (inner ℝ (z x) (v y) + inner ℝ (v x) (z y)) := by
    unfold A
    rw [fderiv_const_mul (differentiable_pair x y).differentiableAt]
    simp [hlin]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  rw [hcross]
  unfold matrixPair
  ring

theorem fderiv_edge_sum {H : Amb 3 → ℝ} (hH : Differentiable ℝ H)
    (v z : Site R R → Amb 3) :
    fderiv ℝ (fun w => ∑ e : Bond R, H (diff w e)) v z =
      ∑ e : Bond R, inner ℝ (gradient H (diff v e)) (diff z e) := by
  have hd (e : Bond R) : Differentiable ℝ (fun w : Site R R → Amb 3 => diff w e) := by
    unfold diff
    fun_prop
  rw [fderiv_fun_sum (A := fun e w => H (diff w e))
    (fun e _ => (hH.comp (hd e)).differentiableAt)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show (fun w : Site R R → Amb 3 => H (diff w e)) =
    H ∘ (fun w => diff w e) by rfl, fderiv_comp v hH.differentiableAt
      (hd e).differentiableAt, ContinuousLinearMap.comp_apply, inner_gradient_left]
  congr 1
  let D : (Site R R → Amb 3) →L[ℝ] Amb 3 :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb 3) e.tip -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb 3) e.1
  change (fderiv ℝ D v) z = D z
  rw [D.fderiv]

theorem fderiv_objective {d : Tests} {c : ℝ}
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : K.transpose = K)
    (hXi : Differentiable ℝ (Xi d c)) (v z : Site R R → Amb 3) :
    fderiv ℝ (objective d c K) v z =
      matrixPair (K - c • lapMatrix R) z v +
      ∑ e : Bond R, inner ℝ (gradient (Xi d c) (diff v e)) (diff z e) := by
  have hsym : (K - c • lapMatrix R).transpose = K - c • lapMatrix R := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hK, lapMatrix_transpose]
  unfold objective
  rw [fderiv_fun_add (differentiable_matrixEnergy _).differentiableAt
    (by apply Differentiable.differentiableAt; apply Differentiable.fun_sum
        intro e he
        apply hXi.comp
        unfold diff
        fun_prop)]
  simp only [add_apply]
  rw [fderiv_matrixEnergy hsym, fderiv_edge_sum hXi]

end
end SigmaModel.Replace.Compare
