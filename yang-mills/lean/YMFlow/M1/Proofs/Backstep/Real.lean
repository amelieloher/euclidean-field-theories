module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Covariance

/-!
# Backstep, helper: the Gaussian field of the torus, restricted to a set of links of `ℤ⁴`

For a set `H` of links of `ℤ⁴` and a positive semidefinite covariance `Γ` of the torus, the field
`x ↦ (1_H(e) (fieldOfCoord x)(e mod L))_e` under `N(0, covMatT Γ)` is a centred Gaussian field of `ℤ⁴`
with the covariance `1_H 1_H Γ(e mod L, e' mod L) δ_{ab}`; so `GaussCompare.Realized` computes its
polynomial expectations.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix

variable {N : ℕ} {L : ℕ+} (H : Link ℤ → Prop) [DecidablePred H]

/-- The field `1_H(e) (fieldOfCoord x)(e mod L)`. -/
def yField (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) : Field ℤ (Lie N) :=
  fun e => if H e then fieldOfCoord x (projLink L e) else 0

/-- Its covariance `1_H 1_H Γ(e mod L, e' mod L) δ_{ab}`. -/
def covX (Γ : Link (Torus L) → Link (Torus L) → ℝ) : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ :=
  fun q q' => if H q.1 ∧ H q'.1 then covMatT (N := N) Γ (projLink L q.1, q.2) (projLink L q'.1, q'.2)
    else 0

/-- The matrix of the coordinates of `yField` at the links `e_1, …, e_l`. -/
def selT {l : ℕ} (es : Fin l → Link ℤ) :
    Matrix (Fin l × LieIdx N) (Link (Torus L) × LieIdx N) ℝ :=
  fun p q => if H (es p.1) ∧ q = (projLink L (es p.1), p.2) then 1 else 0

theorem inner_lieBasis_sum (a : LieIdx N) (c : LieIdx N → ℝ) :
    inner ℝ (lieBasis N a) (∑ a', c a' • lieBasis N a') = c a :=
  (lieBasis N).orthonormal.inner_right_fintype c a

theorem coordVec_yField (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) {l : ℕ}
    (es : Fin l → Link ℤ) : coordVec (yField H x) es = matCLM (selT (N := N) (L := L) H es) x := by
  classical
  rw [matCLM_apply]
  unfold coordVec
  congr 1
  funext p
  simp only [Matrix.mulVec, dotProduct, selT]
  by_cases h : H (es p.1)
  · simp only [h, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, yField, fieldOfCoord]
    exact inner_lieBasis_sum p.2 _
  · simp [h, yField]

theorem selT_mul (Γ : Link (Torus L) → Link (Torus L) → ℝ) {l : ℕ} (es : Fin l → Link ℤ) :
    selT (N := N) H es * covMatT (N := N) Γ * (selT (N := N) H es)ᵀ = covMatGen (covX (N := N) H Γ) es := by
  classical
  ext p p'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, selT, covMatGen, covX]
  by_cases h1 : H (es p.1) <;> by_cases h2 : H (es p'.1)
  · simp [h1, h2, ite_mul, mul_ite, Finset.sum_ite_eq']
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem measurable_yField :
    Measurable (fun x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) => yField H x) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : H e
  · simp only [yField, h, if_true, fieldOfCoord]
    exact (continuous_finsetSum _ fun a _ =>
      (PiLp.continuous_apply 2 _ _).smul continuous_const).measurable
  · simp only [yField, h, if_false]
    exact measurable_const

theorem isCentred_yField {Γ : Link (Torus L) → Link (Torus L) → ℝ}
    (hS : (covMatT (N := N) Γ).PosSemidef) :
    IsCentredGaussianField (multivariateGaussian 0 (covMatT (N := N) Γ)) (yField H) (covX (N := N) H Γ) := by
  classical
  refine ⟨measurable_yField H, fun l es => ?_⟩
  have hps : (covMatGen (covX (N := N) H Γ) es).PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same (selT (N := N) H es)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, selT_mul] at h
  refine ⟨hps, ?_⟩
  have : (fun x => coordVec (yField H x) es) = matCLM (selT (N := N) (L := L) H es) :=
    funext fun x => coordVec_yField H x es
  rw [this, map_matCLM_multivariateGaussian hS, selT_mul]

/-- The mean `1_H(e) μ(e mod L)`. -/
def meanX (μ : Field (Torus L) (Lie N)) : Field ℤ (Lie N) :=
  fun e => if H e then μ (projLink L e) else 0

/-- **E1**: the expectation of `P(1_H (μ + Z)(· mod L))` under the torus Gaussian is the Gaussian
polynomial expectation with the mean and covariance restricted to `H`. -/
theorem integral_eval_eq {Γ : Link (Torus L) → Link (Torus L) → ℝ}
    (hS : (covMatT (N := N) Γ).PosSemidef) {d : ℕ} (P : Poly N d) (μ : Field (Torus L) (Lie N))
    (hreal : GaussCompare.Realized P (meanX H μ) (covX (N := N) H Γ)) :
    ∫ x, P.eval (fun e => if H e then (μ + fieldOfCoord x) (projLink L e) else 0)
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) =
      gaussPolyExpGen P (meanX H μ) (covX (N := N) H Γ) := by
  have hX : (fun x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) =>
      (fun e => if H e then (μ + fieldOfCoord x) (projLink L e) else 0) - meanX H μ) =
      yField H := by
    funext x e
    by_cases h : H e <;> simp [h, yField, meanX]
  have := hreal (EuclideanSpace ℝ (Link (Torus L) × LieIdx N))
    (multivariateGaussian 0 (covMatT (N := N) Γ))
    (fun x => fun e => if H e then (μ + fieldOfCoord x) (projLink L e) else 0)
    (by rw [hX]; exact isCentred_yField H hS)
  exact this.2.2

end YMFlow.M1.Backstep
