module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Sign

/-!
# Symmetric Taylor tensors for smooth energies

The cubic and quartic Taylor terms at paper lines 1439–1441
use symmetric derivatives of smooth, possibly nonanalytic functions.
-/

open scoped ContDiff

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℝ} (hF : ContDiff ℝ ∞ F)

include hF

private theorem ordFive_head_swap (k : ℕ) (x : E) (v : Fin (k + 2) → E) :
    iteratedFDeriv ℝ (k + 2) F x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (k + 2) F x v := by
  let G (v : Fin (k + 2) → E) := fun y => iteratedFDeriv ℝ k F y (Fin.tail (Fin.tail v))
  have hG (v : Fin (k + 2) → E) : ContDiff ℝ ∞ (G v) :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp (hF.iteratedFDeriv_right (by simp))
  have hD (v : Fin (k + 2) → E) :
      iteratedFDeriv ℝ (k + 2) F x v = fderiv ℝ (fderiv ℝ (G v)) x (v 0) (v 1) := by
    have hd := hF.differentiable_iteratedFDeriv (m := k + 1)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (k + 1)))
    rw [(hd x).iteratedFDeriv_succ_apply_left']
    have hv (y : E) : iteratedFDeriv ℝ (k + 1) F y (Fin.tail v) = fderiv ℝ (G v) y (v 1) := by
      have hh := hF.differentiable_iteratedFDeriv (m := k)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
      rw [(hh y).iteratedFDeriv_succ_apply_left']
      rfl
    simp_rw [hv]
    have hd := ((hG v).fderiv_right (m := 1) (by simp)).differentiable (by simp) x
    rw [fderiv_clm_apply hd (differentiableAt_const (v 1))]
    have hzero : fderiv ℝ (fun _ : E => v 1) x = 0 := congrFun (fderiv_const (v 1)) x
    rw [hzero, ContinuousLinearMap.comp_zero, zero_add]
    rfl
  have he : G (v ∘ Equiv.swap 0 1) = G v := by
    unfold G
    congr 2
  rw [hD, hD, he, Function.comp_apply, Equiv.swap_apply_left, Function.comp_apply, Equiv.swap_apply_right]
  exact ((hG v).contDiffAt.isSymmSndFDerivAt (by simp)) _ _

private theorem ordFive_adjacent_swap (k : ℕ) (x : E) (v : Fin (k + 1) → E) (i : Fin k) :
    iteratedFDeriv ℝ (k + 1) F x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (k + 1) F x v := by
  induction k generalizing x with
  | zero => exact i.elim0
  | succ k ih =>
    induction i using Fin.cases with
    | zero => exact ordFive_head_swap hF k x v
    | succ i =>
      have hd := hF.differentiable_iteratedFDeriv (m := k + 1)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (k + 1)))
      rw [(hd x).iteratedFDeriv_succ_apply_left', (hd x).iteratedFDeriv_succ_apply_left']
      have he : i.succ.castSucc = i.castSucc.succ := by ext; rfl
      have hzero : (v ∘ Equiv.swap i.succ.castSucc i.succ.succ) 0 = v 0 := by
        rw [Function.comp_apply, he, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
          (Fin.succ_ne_zero _).symm]
      rw [hzero]
      congr 2
      funext y
      have hs : Fin.tail (v ∘ Equiv.swap i.succ.castSucc i.succ.succ) =
          Fin.tail v ∘ Equiv.swap i.castSucc i.succ := by
        funext j
        simp only [Fin.tail_def, Function.comp_apply]
        rw [he]
        by_cases h₁ : j = i.castSucc
        · subst j
          simp only [Equiv.swap_apply_left]
        · by_cases h₂ : j = i.succ
          · subst j
            simp only [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (Fin.succ_injective _ h)) (fun h => h₂ (Fin.succ_injective _ h)),
              Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      rw [hs, ih y (Fin.tail v) i]

/-- Every permutation of the inputs of a smooth real Taylor tensor
leaves its evaluation invariant. -/
public theorem ordFive_iterated_symm (k : ℕ) (x : E) (v : Fin k → E) (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k F x (v ∘ σ) = iteratedFDeriv ℝ k F x v := by
  cases k with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
  | succ k =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hσ using Submonoid.closure_induction generalizing v with
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      exact ordFive_adjacent_swap hF k x v i
    | one => rfl
    | mul a b _ _ ha hb =>
      change iteratedFDeriv ℝ (k + 1) F x ((v ∘ a) ∘ b) = _
      rw [hb, ha]

end Phi44.Proofs
