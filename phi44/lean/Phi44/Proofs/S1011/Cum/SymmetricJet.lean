module

public import Phi44.Defs.S8a.Coords
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

/-!
# Symmetry of the fourth derivative of a smooth energy

The tensor bound at paper line 3732 uses symmetry in the four derivative
sites. This follows by commuting adjacent derivative directions.
-/

public section

open scoped ContDiff Matrix

namespace Phi44.Proofs.Cum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_head_swap {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (x a b : E) (w : Fin k → E) :
    iteratedFDeriv ℝ (k + 2) f x (Matrix.vecCons a (Matrix.vecCons b w)) =
      iteratedFDeriv ℝ (k + 2) f x (Matrix.vecCons b (Matrix.vecCons a w)) := by
  let G (z : E) := iteratedFDeriv ℝ k f z w
  have hd (j : ℕ) (z : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) z :=
    (hf.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)) z
  have hs : ContDiff ℝ 2 G :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ w).contDiff.comp
      (hf.iteratedFDeriv_right (by rw [← Nat.cast_ofNat (R := ℕ∞ω) (n := 2), ← Nat.cast_add]; simp))
  have h₁ (u : E) :
      (fun z => iteratedFDeriv ℝ (k + 1) f z (Matrix.vecCons u w)) =
        fun z => fderiv ℝ G z u := by
    funext z
    exact (hd k z).iteratedFDeriv_succ_apply_left' (m := Matrix.vecCons u w)
  have h₂ (u v : E) :
      iteratedFDeriv ℝ (k + 2) f x (Matrix.vecCons u (Matrix.vecCons v w)) =
        fderiv ℝ (fun z => fderiv ℝ G z v) x u := by
    rw [(hd (k + 1) x).iteratedFDeriv_succ_apply_left']
    exact
      congrArg (fun p : (E → ℝ) => fderiv ℝ p x u) (h₁ v)
  rw [h₂, h₂]
  have hGd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hs.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable (by norm_num) x
  rw [fderiv_clm_apply hGd (differentiableAt_const b),
    fderiv_clm_apply hGd (differentiableAt_const a)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hs.contDiffAt.isSymmSndFDerivAt (by simp) a b

private theorem smooth_adjacent_swap {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (i : Fin k) (x : E) (w : Fin (k + 1) → E) :
    iteratedFDeriv ℝ (k + 1) f x (w ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (k + 1) f x w := by
  induction k generalizing x with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have he : w = Matrix.vecCons (w 0) (Matrix.vecCons (w 1) (Fin.tail (Fin.tail w))) := by
        ext j
        refine Fin.cases (by rfl) (fun u => Fin.cases (by rfl) (fun _ => rfl) u) j
      change iteratedFDeriv ℝ (k + 2) f x (w ∘ Equiv.swap 0 1) = _
      rw [he, Matrix.cons_cons_comp_swap_zero_one]
      exact smooth_head_swap hf k x _ _ _
    · have he : w = Matrix.vecCons (w 0) (Fin.tail w) := by
        ext j
        exact Fin.cases (by rfl) (fun _ => rfl) j
      have hh : (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) =
          Matrix.vecCons (w 0) (Fin.tail w ∘ Equiv.swap j.castSucc j.succ) := by
        conv_lhs => rw [he]
        exact (Matrix.cons_swap (w 0) (Fin.tail w) j.castSucc j.succ).symm
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) x :=
        hf.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top (k + 1)) x
      rw [hh, hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
      change fderiv ℝ (fun z => iteratedFDeriv ℝ (k + 1) f z
        (Fin.tail w ∘ Equiv.swap j.castSucc j.succ)) x (w 0) =
          fderiv ℝ (fun z => iteratedFDeriv ℝ (k + 1) f z (Fin.tail w)) x (w 0)
      rw [show (fun z => iteratedFDeriv ℝ (k + 1) f z (Fin.tail w ∘ Equiv.swap j.castSucc j.succ)) =
        (fun z => iteratedFDeriv ℝ (k + 1) f z (Fin.tail w)) from funext fun z => ih j z _]

/-- Smooth iterated derivatives are invariant under permutations of their directions. -/
theorem smooth_iteratedFDeriv_perm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (σ : Equiv.Perm (Fin (k + 1))) (x : E) (w : Fin (k + 1) → E) :
    iteratedFDeriv ℝ (k + 1) f x (w ∘ σ) = iteratedFDeriv ℝ (k + 1) f x w := by
  let S : Submonoid (Equiv.Perm (Fin (k + 1))) :=
    { carrier := {σ | ∀ w : Fin (k + 1) → E,
        iteratedFDeriv ℝ (k + 1) f x (w ∘ σ) = iteratedFDeriv ℝ (k + 1) f x w}
      one_mem' := fun _ => rfl
      mul_mem' := fun h₁ h₂ w => (h₂ (w ∘ _)).trans (h₁ w) }
  have hS : S = ⊤ := by
    apply top_unique
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ, Submonoid.closure_le]
    rintro _ ⟨j, rfl⟩
    exact smooth_adjacent_swap hf k j x
  have hσ : σ ∈ S := by rw [hS]; trivial
  exact hσ w

end Phi44.Proofs.Cum
