module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Calc.Parameter
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Calculus of the transported observable

Expand the matrix entry into its two fine indices and apply the product
rule. The field derivative is the one read in paper lines 1606–1610.
-/

open Finset MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {X Y : Type} [Fintype X] [DecidableEq X]

private theorem partial_sum (i : X) {ι : Type*} (s : Finset ι) (f : ι → (X → ℝ) → ℝ)
    (hf : ∀ j ∈ s, Differentiable ℝ (f j)) (φ : X → ℝ) :
    sitePartial i (fun ψ => ∑ j ∈ s, f j ψ) φ = ∑ j ∈ s, sitePartial i (f j) φ := by
  unfold sitePartial
  rw [fderiv_fun_sum (fun j hj => hf j hj φ), _root_.sum_apply]

private theorem partial_mul (i : X) {f g : (X → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (φ : X → ℝ) :
    sitePartial i (fun ψ => f ψ * g ψ) φ =
      sitePartial i f φ * g φ + f φ * sitePartial i g φ := by
  simp only [sitePartial, fderiv_fun_mul (hf φ) (hg φ), add_apply, smul_apply, smul_eq_mul]
  ring

omit [DecidableEq X] in
/-- The entry of the transported observable as a finite site sum. -/
public theorem transported_entry (Q : (X → ℝ) → Matrix X X ℝ) (J : (X → ℝ) → Matrix X Y ℝ)
    (y z : Y) (φ : X → ℝ) :
    ((J φ)ᵀ * Q φ * J φ) y z = ∑ x, ∑ u, J φ x y * Q φ x u * J φ u z := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  exact sum_comm

/-- Entrywise differentiation in the fine field. -/
public theorem transported_partial {Q : (X → ℝ) → Matrix X X ℝ} {J : (X → ℝ) → Matrix X Y ℝ}
    (hQ : ∀ x u, Differentiable ℝ fun φ => Q φ x u)
    (hJ : ∀ x y, Differentiable ℝ fun φ => J φ x y)
    (i : X) (y z : Y) (φ : X → ℝ) :
    sitePartial i (fun ψ => ((J ψ)ᵀ * Q ψ * J ψ) y z) φ =
      ∑ x, ∑ u,
        (sitePartial i (fun ψ => J ψ x y) φ * Q φ x u * J φ u z +
          J φ x y * sitePartial i (fun ψ => Q ψ x u) φ * J φ u z +
          J φ x y * Q φ x u * sitePartial i (fun ψ => J ψ u z) φ) := by
  simp_rw [transported_entry]
  rw [partial_sum]
  · refine sum_congr rfl fun x _ => ?_
    rw [partial_sum]
    · refine sum_congr rfl fun u _ => ?_
      rw [partial_mul i ((hJ x y).fun_mul (hQ x u)) (hJ u z),
        partial_mul i (hJ x y) (hQ x u)]
      ring
    · exact fun u _ => ((hJ x y).fun_mul (hQ x u)).fun_mul (hJ u z)
  · exact fun x _ => Differentiable.fun_sum fun u _ => ((hJ x y).fun_mul (hQ x u)).fun_mul (hJ u z)

omit [DecidableEq X] in
/-- The entry with one transfer replaced by the difference of the two
transfers, expanded at the two endpoint columns. -/
public theorem transported_sub (Q : (X → ℝ) → Matrix X X ℝ) (J₀ J₁ : (X → ℝ) → Matrix X Y ℝ)
    (y z : Y) (φ : X → ℝ) :
    ((J₁ φ)ᵀ * Q φ * J₁ φ) y z - ((J₀ φ)ᵀ * Q φ * J₀ φ) y z =
      ∑ x, ∑ u, ((J₁ φ x y - J₀ φ x y) * Q φ x u * J₁ φ u z +
        J₀ φ x y * Q φ x u * (J₁ φ u z - J₀ φ u z)) := by
  rw [transported_entry, transported_entry, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- Uniform exponential coordinate bounds imply exponential growth of
the Fréchet derivative in the finite field space. -/
public theorem expGradient_of_site {F : (X → ℝ) → ℝ} (hF : Differentiable ℝ F)
    {C a : ℝ} (hC : 0 ≤ C) (hG : ∀ φ i, |sitePartial i F φ| ≤ C * Real.exp (a * ‖φ‖)) :
    HasExpGradient F := by
  refine ⟨hF, (Fintype.card X : ℝ) * C, a, fun φ => ?_⟩
  let L := fderiv ℝ F φ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖L v‖ ≤ _
  rw [congrArg L (pi_eq_sum_univ' v), map_sum]
  calc
    _ ≤ ∑ i, ‖L (v i • Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : X, ‖v‖ * (C * Real.exp (a * ‖φ‖)) := by
      refine sum_le_sum fun i _ => ?_
      rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
        (hG φ i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Phi44.Proofs.Fresh
