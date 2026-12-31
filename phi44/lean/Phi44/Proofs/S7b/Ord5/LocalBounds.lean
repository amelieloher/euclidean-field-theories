module

public import Phi44.Defs.S7b.LocalFactor
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Operations on local factor bounds

Paper lines 1453 and 1467 use addition of scalar energy pieces and
lowering of weight exponents.
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {r p : ℝ} {w W : TorusField N}

/-- The growing envelope is nonnegative for a nonnegative weight. -/
public theorem ordFive_growth_nonneg (hw : ∀ x, 0 ≤ w x) {k : ℕ}
    (ys : Fin k → TorusSite N) (z : TorusField N) : 0 ≤ envGrowth r w ys z :=
  sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hw x) (Real.exp_nonneg _))
    (sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- Increasing the weight increases the envelope. -/
public theorem ordFive_growth_weight (hw : ∀ x, w x ≤ W x) {k : ℕ}
    (ys : Fin k → TorusSite N) (z : TorusField N) : envGrowth r w ys z ≤ envGrowth r W ys z := by
  unfold envGrowth
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hw x) (Real.exp_nonneg _)) (sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- A local bound remains valid with a larger size and weight. -/
public theorem ordFive_local_mono {l : ℕ} {F : TorusField N → (Fin l → TorusSite N) → ℝ}
    {s S : ℝ} (h : IsLocalFactor r p s w F) (hS : s ≤ S)
    (hw : ∀ x, 0 ≤ w x) (hW : ∀ x, w x ≤ W x) : IsLocalFactor r p S W F := by
  refine ⟨h.differentiable, h.differentiable_fderiv, h.nonneg.trans hS, ?_⟩
  intro i hi z us xs
  exact (h.bound i hi z us xs).trans
    (mul_le_mul hS (ordFive_growth_weight hW _ _) (ordFive_growth_nonneg hw _ _) (h.nonneg.trans hS))

/-- The factor bounds are stable under linear combinations of smooth
scalar functions. -/
public theorem ordFive_local_affine {F G : TorusField N → ℝ} {s t : ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (h : IsLocalFactor r p s w (fun z (_ : Fin 0 → TorusSite N) => F z))
    (k : IsLocalFactor r p t w (fun z (_ : Fin 0 → TorusSite N) => G z))
    (a : ℝ) :
    IsLocalFactor r p (|a| * s + t) w (fun z (_ : Fin 0 → TorusSite N) => a * F z + G z) := by
  have hs : ContDiff ℝ ∞ (fun z => a * F z + G z) := (hF.const_smul a).add hG
  refine ⟨fun _ => hs.differentiable (by simp), fun _ _ => ?_,
    add_nonneg (mul_nonneg (abs_nonneg _) h.nonneg) k.nonneg, ?_⟩
  · exact (hs.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  · intro l hl z us xs
    have hFl : ContDiff ℝ l F := hF.of_le (by simp)
    have hGl : ContDiff ℝ l G := hG.of_le (by simp)
    change |derivEntry l (fun z => a • F z + G z) z us| ≤ _
    have hd :
        derivEntry l (fun z => a • F z + G z) z us = a * derivEntry l F z us + derivEntry l G z us := by
      unfold derivEntry
      rw [fun_iteratedFDeriv_add_apply (hFl.const_smul a).contDiffAt hGl.contDiffAt,
        iteratedFDeriv_const_smul_apply' hFl.contDiffAt, add_apply, smul_apply, smul_eq_mul]
    rw [hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.bound l hl z us xs) (abs_nonneg _))
      (k.bound l hl z us xs)

/-- Bounded higher derivatives are preserved by affine combinations. -/
public theorem ordFive_bounded_affine {X : Type} [Fintype X] {F G : (X → ℝ) → ℝ}
    (hF : HasBoundedHigherDerivs F) (hG : HasBoundedHigherDerivs G) (a : ℝ) :
    HasBoundedHigherDerivs (fun z => a * F z + G z) := by
  refine ⟨(hF.contDiff.const_smul a).add hG.contDiff, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hF.bounded k hk
  obtain ⟨D, hD⟩ := hG.bounded k hk
  refine ⟨|a| * C + D, fun z => ?_⟩
  have hf : ContDiff ℝ k F := hF.contDiff.of_le (by simp)
  have hg : ContDiff ℝ k G := hG.contDiff.of_le (by simp)
  change ‖iteratedFDeriv ℝ k (fun z => a • F z + G z) z‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply (hf.const_smul a).contDiffAt hg.contDiffAt,
    iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)) (hD z))

end Phi44.Proofs
