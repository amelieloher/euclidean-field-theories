module

public import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Mathlib.Tactic.Linarith

/-!
# The form `⟨B ∂a, B ∂b⟩`

`gradForm B a b u = ⟨B ∂a(u), B ∂b(u)⟩`, the integrand of the energy of the diffusion with the mobility `Bᵀ B`. For functions of class
`C¹` which grow, with their gradients, at most polynomially it is continuous and grows at most polynomially; and
`2 ⟨B ∂(g f), B ∂f⟩ - ⟨B ∂(f²), B ∂g⟩ = 2 g |B ∂f|²` (`gradForm_leibniz`). Paper `paper/phi44eps.tex`, line 6599.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Matrix Topology

namespace Phi44Eps.Proofs.Regularises

open _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `⟨B ∂a(u), B ∂b(u)⟩`. -/
@[expose] noncomputable def gradForm (B : Matrix X X ℝ) (a b : (X → ℝ) → ℝ) (u : X → ℝ) : ℝ :=
  (B *ᵥ spinGradient a u) ⬝ᵥ (B *ᵥ spinGradient b u)

theorem gradForm_self_nonneg (B : Matrix X X ℝ) (a : (X → ℝ) → ℝ) (u : X → ℝ) : 0 ≤ gradForm B a a u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem continuous_spinGradient {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (spinGradient f) :=
  continuous_pi fun _ => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_gradForm (B : Matrix X X ℝ) {a b : (X → ℝ) → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) : Continuous (gradForm B a b) :=
  (continuous_const.matrix_mulVec (continuous_spinGradient ha)).dotProduct (continuous_const.matrix_mulVec (continuous_spinGradient hb))

theorem growth_gradForm (B : Matrix X X ℝ) {a b : (X → ℝ) → ℝ} (ha : IsPolyC1 a) (hb : IsPolyC1 b) : HasPolyGrowth (gradForm B a b) := by
  let T : (X → ℝ) →L[ℝ] X → ℝ := (Matrix.toLin' B).toContinuousLinearMap
  have hT (v : X → ℝ) : ‖B *ᵥ v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
  refine growth_mono (growth_mul (growth_norm ha.growth_gradient) (growth_norm hb.growth_gradient)) ((Fintype.card X : ℝ) * (‖T‖ * ‖T‖)) fun u => ?_
  have h1 : ‖gradForm B a b u‖ ≤ (Fintype.card X : ℝ) * (‖B *ᵥ spinGradient a u‖ * ‖B *ᵥ spinGradient b u‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm (B *ᵥ spinGradient a u) x) (norm_le_pi_norm (B *ᵥ spinGradient b u) x) (abs_nonneg _) (norm_nonneg _)
  refine h1.trans ?_
  rw [mul_assoc, norm_mul, norm_norm, norm_norm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_mul_mul_comm]
  exact mul_le_mul (hT _) (hT _) (norm_nonneg _) (by positivity)

omit [DecidableEq X] in
theorem growth_sqrt {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) : HasPolyGrowth fun u => √(F u) := by
  refine growth_mono (growth_add hF (HasPolyGrowth.const (X := X) (1 : ℝ))) 1 fun u => ?_
  have h0 := abs_nonneg (F u)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul, abs_one, Real.norm_of_nonneg (by positivity)]
  refine (Real.sqrt_le_sqrt (le_abs_self _)).trans ((Real.sqrt_le_left (by positivity)).2 ?_)
  nlinarith only [h0]

theorem spinGradient_mul {a b : (X → ℝ) → ℝ} (ha : IsPolyC1 a) (hb : IsPolyC1 b) (u : X → ℝ) :
    spinGradient (fun u => a u * b u) u = a u • spinGradient b u + b u • spinGradient a u := by
  funext x
  simp only [spinGradient]
  rw [fderiv_fun_mul (ha.contDiff.differentiable one_ne_zero u) (hb.contDiff.differentiable one_ne_zero u)]
  rfl

theorem isPolyC1_mul {a b : (X → ℝ) → ℝ} (ha : IsPolyC1 a) (hb : IsPolyC1 b) : IsPolyC1 fun u => a u * b u := by
  refine ⟨ha.contDiff.mul hb.contDiff, growth_mul ha.growth hb.growth, ?_⟩
  refine growth_mono (growth_add (growth_mul ha.growth (growth_norm hb.growth_gradient)) (growth_mul hb.growth (growth_norm ha.growth_gradient))) 1 fun u => ?_
  rw [spinGradient_mul ha hb, one_mul, Real.norm_of_nonneg (by positivity), abs_mul, abs_mul, abs_norm, abs_norm, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
    ← norm_smul, ← norm_smul]
  exact norm_add_le _ _

theorem isPolyC1_sq {a : (X → ℝ) → ℝ} (ha : IsPolyC1 a) : IsPolyC1 fun u => a u ^ 2 := by
  simpa only [sq] using isPolyC1_mul ha ha

/-- The rule of Leibniz for the energy. -/
theorem gradForm_leibniz (B : Matrix X X ℝ) {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (hg : IsPolyC1 g) (u : X → ℝ) :
    2 * gradForm B (fun u => g u * f u) f u - gradForm B (fun u => f u ^ 2) g u = 2 * (g u * gradForm B f f u) := by
  have h : spinGradient (fun u => f u ^ 2) u = f u • spinGradient f u + f u • spinGradient f u := by
    simp only [sq]
    exact spinGradient_mul hf hf u
  simp only [gradForm]
  rw [spinGradient_mul hg hf, h]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (B *ᵥ spinGradient g u)]
  ring

end Phi44Eps.Proofs.Regularises
