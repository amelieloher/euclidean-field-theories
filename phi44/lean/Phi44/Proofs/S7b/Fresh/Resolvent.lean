module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S12.OneLink.Dir
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

/-!
# Finite differences of transfer columns

Subtracting the two transfer equations gives the finite-difference
version of the response identity at paper lines 1598–1599.
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs.Fresh

variable {X Y : Type*} [Fintype X] [DecidableEq X]

private theorem partial_add (i : X) {f g : (X → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    sitePartial i (fun ψ => f ψ + g ψ) = fun ψ => sitePartial i f ψ + sitePartial i g ψ := by
  funext ψ
  simp only [sitePartial, fderiv_fun_add (hf ψ) (hg ψ), add_apply]

private theorem partial_sub (i : X) {f g : (X → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    sitePartial i (fun ψ => f ψ - g ψ) = fun ψ => sitePartial i f ψ - sitePartial i g ψ := by
  funext ψ
  simp only [sitePartial, fderiv_fun_sub (hf ψ) (hg ψ), sub_apply]

private theorem partial_smooth (i : X) {f : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sitePartial i f) :=
  oneLinkDir_contDiff hf _

/-- Subtract the equations with the same datum and two potentials
differing by an increment `G`. -/
public theorem transfer_difference_equation
    {W G : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) (hG : ContDiff ℝ ∞ G)
    {T : X → Y → ℝ} {J₀ J₁ : (X → ℝ) → X → Y → ℝ}
    (h₀ : IsTransferMatrix W T J₀)
    (h₁ : IsTransferMatrix (fun ψ => W ψ + G ψ) T J₁)
    (y : Y) (φ : X → ℝ) (I : Fin 1 → X) :
    hsOperator (fun ψ => W ψ + G ψ) (fun ψ I' => J₁ ψ (I' 0) y - J₀ ψ (I' 0) y) φ I =
      -(∑ z, sitePartial z G φ * sitePartial z (fun ψ => J₀ ψ (I 0) y) φ) -
        ∑ z, sitePartial (I 0) (sitePartial z G) φ * J₀ φ z y := by
  have d₀ (x : X) : Differentiable ℝ (fun ψ => J₀ ψ x y) :=
    (h₀.contDiff x y).differentiable (by simp)
  have d₁ (x : X) : Differentiable ℝ (fun ψ => J₁ ψ x y) :=
    (h₁.contDiff x y).differentiable (by simp)
  have dd₀ (u z : X) : Differentiable ℝ (sitePartial z fun ψ => J₀ ψ u y) :=
    (partial_smooth z (h₀.contDiff u y)).differentiable (by simp)
  have dd₁ (u z : X) : Differentiable ℝ (sitePartial z fun ψ => J₁ ψ u y) :=
    (partial_smooth z (h₁.contDiff u y)).differentiable (by simp)
  have dW := hW.differentiable (by simp)
  have dG := hG.differentiable (by simp)
  have ddW (z : X) := (partial_smooth z hW).differentiable (by simp)
  have ddG (z : X) := (partial_smooth z hG).differentiable (by simp)
  have hsub :
      hsOperator (fun ψ => W ψ + G ψ) (fun ψ I' => J₁ ψ (I' 0) y - J₀ ψ (I' 0) y) φ I =
        hsOperator (fun ψ => W ψ + G ψ) (fun ψ I' => J₁ ψ (I' 0) y) φ I -
        hsOperator (fun ψ => W ψ + G ψ) (fun ψ I' => J₀ ψ (I' 0) y) φ I := by
    unfold hsOperator
    simp only [Fin.sum_univ_one, Function.update_self, partial_sub _ (d₁ _) (d₀ _),
      partial_sub _ (dd₁ _ _) (dd₀ _ _)]
    rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
    congr 1 <;> exact sum_congr rfl fun z _ => by ring
  have hpotential :
      hsOperator (fun ψ => W ψ + G ψ) (fun ψ I' => J₀ ψ (I' 0) y) φ I =
        hsOperator W (fun ψ I' => J₀ ψ (I' 0) y) φ I +
          ((∑ z, sitePartial z G φ * sitePartial z (fun ψ => J₀ ψ (I 0) y) φ) +
            ∑ z, sitePartial (I 0) (sitePartial z G) φ * J₀ φ z y) := by
    unfold hsOperator
    simp only [Fin.sum_univ_one, Function.update_self,
      partial_add _ dW dG, partial_add _ (ddW _) (ddG _)]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [hsub, hpotential, h₁.equation, h₀.equation]
  ring

end Phi44.Proofs.Fresh
