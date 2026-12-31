module

public import Phi44Eps.Statements.Foundations.FndA.Reflection
import Phi44Eps.Proofs.Foundations.ReflectedCoupling.Mixture
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two copies with a positive semidefinite coupling

Background for `paper/phi44eps.tex`, lines 1071 and 1095. Target: `reflectedCoupling`.

A positive semidefinite `K` is a finite sum of squares, `⟨φ,Kψ⟩ = ∑_b u_b(φ) u_b(ψ)` with linear forms `u_b`. With independent standard Gaussian variables `z_b`,
`e^{⟨φ,Kψ⟩} = E[W(φ,z) W(ψ,z)]` for `W(φ,z) = ∏_b e^{z_b u_b(φ) - u_b(φ)²/2}`. So the kernel is a mixture of products, and `Mixture.lean` applies. The integrability on the product space
follows from `⟨φ,Kψ⟩ ≤ ⟨φ,Kφ⟩/2 + ⟨ψ,Kψ⟩/2`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Phi44Eps.Proofs

namespace ReflectedCoupling

variable {B : Type*} [Fintype B]

/-- The law of independent standard Gaussian variables. -/
private noncomputable abbrev noise (B : Type*) [Fintype B] : Measure (B → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The Gaussian factor of one copy. -/
private noncomputable def factor (u z : B → ℝ) : ℝ := ∏ b, Real.exp (u b * z b - u b ^ 2 / 2)

private theorem factor_mul (u v z : B → ℝ) : factor u z * factor v z = ∏ b, Real.exp (-(u b ^ 2 / 2 + v b ^ 2 / 2)) * Real.exp ((u b + v b) * z b) := by
  rw [factor, factor, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem integrable_factor_mul (u v : B → ℝ) : Integrable (fun z => factor u z * factor v z) (noise B) := by
  simp only [factor_mul]
  exact Integrable.fintype_prod (f := fun b t => Real.exp (-(u b ^ 2 / 2 + v b ^ 2 / 2)) * Real.exp ((u b + v b) * t))
    fun b => (integrable_exp_mul_gaussianReal _).const_mul _

private theorem integral_factor_mul (u v : B → ℝ) : ∫ z, factor u z * factor v z ∂noise B = Real.exp (∑ b, u b * v b) := by
  simp only [factor_mul]
  rw [integral_fintype_prod_eq_prod fun b t => Real.exp (-(u b ^ 2 / 2 + v b ^ 2 / 2)) * Real.exp ((u b + v b) * t), Real.exp_sum]
  refine prod_congr rfl fun b _ => ?_
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (u b + v b)
  rw [mgf] at h
  rw [integral_const_mul, h, ← Real.exp_add]
  congr 1
  simp only [NNReal.coe_one]
  ring

/-- The form of a positive semidefinite matrix is a finite sum of products of linear forms. -/
private theorem exists_forms {H : Type*} [Fintype H] {K : Matrix H H ℝ} (hK : K.PosSemidef) :
    ∃ (m : ℕ) (w : Fin m → H → ℝ), ∀ φ ψ : H → ℝ, ∑ x, ∑ y, φ x * K x y * ψ y = ∑ b, (∑ x, w b x * φ x) * ∑ y, w b y * ψ y := by
  obtain ⟨m, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hK
  refine ⟨m, w, fun φ ψ => ?_⟩
  have h : ∀ x y, φ x * K x y * ψ y = ∑ b, w b x * φ x * (w b y * ψ y) := fun x y => by
    simp only [hw, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, mul_sum, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  simp only [h, sum_mul_sum]
  exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm

end ReflectedCoupling

open Phi44Eps.Proofs.ReflectedCoupling in
/-- **Two copies with a positive semidefinite coupling.** -/
public theorem reflectedCoupling : Phi44Eps.ReflectedCoupling.Stmt := by
  intro H _ K hK μ ν _ _ F G e hF hG
  obtain ⟨m, w, hw⟩ := exists_forms hK
  let u : (H → ℝ) → Fin m → ℝ := fun φ b => ∑ x, w b x * φ x
  have he : ∀ φ ψ, e φ ψ = ∑ b, u φ b * u ψ b := hw
  have hu : Measurable u := by fun_prop
  have hem : Measurable fun p : (H → ℝ) × (H → ℝ) => e p.1 p.2 := by fun_prop
  have hed : Measurable fun φ => e φ φ := by fun_prop
  have hle : ∀ φ ψ, e φ ψ ≤ e φ φ / 2 + e ψ ψ / 2 := fun φ ψ => by
    rw [he, he, he, sum_div, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun b _ => by linarith only [mul_self_nonneg (u φ b - u ψ b)]
  have hmeas : ∀ {ρ : Measure (H → ℝ)} {f : (H → ℝ) → ℝ}, Integrable (fun φ => f φ * Real.exp (e φ φ / 2)) ρ → AEStronglyMeasurable f ρ := fun {ρ f} hf => by
    refine (hf.1.mul (hed.div_const 2).neg.exp.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun φ => ?_)
    change f φ * Real.exp (e φ φ / 2) * Real.exp (-(e φ φ / 2)) = f φ
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hint : ∀ {ρ σ : Measure (H → ℝ)} [SFinite ρ] [SFinite σ] {f g : (H → ℝ) → ℝ}, Integrable (fun φ => f φ * Real.exp (e φ φ / 2)) ρ →
      Integrable (fun φ => g φ * Real.exp (e φ φ / 2)) σ → Integrable (fun p : (H → ℝ) × (H → ℝ) => f p.1 * g p.2 * Real.exp (e p.1 p.2)) (ρ.prod σ) := by
    intro ρ σ _ _ f g hf hg
    refine (hf.mul_prod hg).mono (((hmeas hf).comp_fst.mul (hmeas hg).comp_snd).mul hem.exp.aestronglyMeasurable) (Filter.Eventually.of_forall fun p => ?_)
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    calc
      _ ≤ |f p.1| * |g p.2| * Real.exp (e p.1 p.1 / 2 + e p.2 p.2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hle _ _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by
        rw [Real.exp_add]
        ring
  have hW : Measurable (Function.uncurry fun φ z => factor (u φ) z) := by
    unfold factor Function.uncurry
    fun_prop
  have hW0 : ∀ φ z, 0 ≤ factor (u φ) z := fun φ z => prod_nonneg fun b _ => (Real.exp_pos _).le
  have hk : ∀ φ ψ, ∫ z, factor (u φ) z * factor (u ψ) z ∂noise (Fin m) = Real.exp (e φ ψ) := fun φ ψ => by rw [integral_factor_mul, he]
  have hi := fun φ ψ => integrable_factor_mul (u φ) (u ψ)
  obtain ⟨iFG, eFG⟩ := integrable_and_integral_eq hW hW0 hi hk (hmeas hF) (hmeas hG) (hint hF hG)
  obtain ⟨iFF, eFF⟩ := integrable_and_integral_eq hW hW0 hi hk (hmeas hF) (hmeas hF) (hint hF hF)
  obtain ⟨iGG, eGG⟩ := integrable_and_integral_eq hW hW0 hi hk (hmeas hG) (hmeas hG) (hint hG hG)
  refine ⟨hint hF hG, ?_, ?_⟩
  · rw [eFF]
    exact integral_nonneg fun z => mul_self_nonneg _
  · rw [eFG, eFF, eGG]
    exact integral_mul_sq_le iFF iFG iGG

end Phi44Eps.Proofs
