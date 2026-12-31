module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Taylor bound for a zero-linear odd observable

The Taylor argument in the proof of the gradient estimate at paper
lines 2516–2525, used again at line 2677.
-/

open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℂ} {k : ℕ}

/-- The next derivative supplies the derivative of an entry along an affine
field path. The path direction is expanded in the site basis. -/
private theorem exports_hasDerivAt_field_entry (hH : ContDiff ℝ (k + 1 : ℕ) H)
    (φ v : TorusField N) (xs : Fin k → TorusSite N) (s : ℝ) :
    HasDerivAt (fun u : ℝ => derivEntryC k H (φ + u • v) xs)
      (∑ y, v y • derivEntryC (k + 1) H (φ + s • v) (Fin.cons y xs)) s := by
  let V := fun _ : Fin k => TorusField N
  let w : (i : Fin k) → V i := fun i => Pi.single (xs i) 1
  let ev : ContinuousMultilinearMap ℝ V ℂ →L[ℝ] ℂ :=
    (show ContinuousMultilinearMap ℝ V ℂ →ₗ[ℝ] ℂ from
      { toFun := fun A => A w
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).mkContinuous (∏ i, ‖w i‖)
      (fun A => by
        change ‖A w‖ ≤ _
        rw [mul_comm]
        exact A.le_opNorm w)
  have he (A : ContinuousMultilinearMap ℝ V ℂ) : ev A = A w := rfl
  have hc : Differentiable ℝ (iteratedFDeriv ℝ k H) :=
    hH.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hp : HasDerivAt (fun u : ℝ => φ + u • v) v s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const v).const_add φ
  have hd := ev.hasFDerivAt.comp_hasDerivAt s
    ((hc (φ + s • v)).hasFDerivAt.comp_hasDerivAt s hp)
  change HasDerivAt (fun u => derivEntryC k H (φ + u • v) xs)
    (ev (fderiv ℝ (iteratedFDeriv ℝ k H) (φ + s • v) v)) s at hd
  rw [he, fderiv_iteratedFDeriv] at hd
  let A := iteratedFDeriv ℝ (k + 1) H (φ + s • v)
  change HasDerivAt (fun u => derivEntryC k H (φ + u • v) xs) (A (Fin.cons v w)) s at hd
  have hb : (∑ y : TorusSite N, v y • Pi.single y (1 : ℝ)) = v := by
    classical
    funext y
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hlin : A.curryLeft v =
      ∑ y : TorusSite N, v y • A.curryLeft (Pi.single y 1) := by
    simp_rw [← map_smul]
    rw [← map_sum]
    rw [hb]
  have heq : A (Fin.cons v w) =
      ∑ y, v y • derivEntryC (k + 1) H (φ + s • v) (Fin.cons y xs) := by
    change A.curryLeft v w = _
    rw [hlin]
    simp only [sum_apply, smul_apply]
    rfl
  rwa [← heq]


private theorem exports_odd_second_zero {F : TorusField N → ℂ}
    (hF : ContDiff ℝ ∞ F) (ho : ∀ φ, F (-φ) = -F φ) (xs : Fin 2 → TorusSite N) :
    derivEntryC 2 F 0 xs = 0 := by
  let L := -(ContinuousLinearMap.id ℝ (TorusField N))
  have hL (φ : TorusField N) : L φ = -φ := rfl
  have he : F ∘ L = -F := funext ho
  have h₂ : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hc := L.iteratedFDeriv_comp_right h₂ (0 : TorusField N) le_rfl
  rw [he, iteratedFDeriv_neg, map_zero] at hc
  let v : Fin 2 → TorusField N := fun i => Pi.single (xs i) 1
  have hc' := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TorusField N) ℂ => A v) hc
  change -derivEntryC 2 F 0 xs = iteratedFDeriv ℝ 2 F 0 (fun i => L (v i)) at hc'
  have hv : (fun i => L (v i)) = fun i => (-1 : ℝ) • v i := by
    funext i
    rw [hL, neg_one_smul]
  rw [hv, ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_two] at hc'
  change -derivEntryC 2 F 0 xs = ((-1 : ℝ) * -1) • derivEntryC 2 F 0 xs at hc'
  norm_num at hc'
  exact neg_eq_self.mp hc'

/-- Integrating twice along the field segment bounds a coordinate
gradient by the weighted sum of the third derivative bounds. -/
public theorem exports_odd_gradient_pointwise {F : TorusField N → ℂ}
    (hF : ContDiff ℝ ∞ F) (ho : ∀ φ, F (-φ) = -F φ) (h₁ : fderiv ℝ F 0 = 0)
    (φ : TorusField N) (x : TorusSite N) (B : TorusSite N → TorusSite N → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖derivEntryC 3 F (t • φ) (Fin.cons z (Fin.cons y ![x]))‖ ≤ B y z) :
    ‖partialAt F x φ‖ ≤ ∑ y, ∑ z, |φ y| * |φ z| * B y z := by
  let xs : Fin 1 → TorusSite N := ![x]
  have hdiff {k : ℕ} (vs : Fin k → TorusSite N) (t : ℝ) :
      HasDerivAt (fun u : ℝ => derivEntryC k F (u • φ) vs)
        (∑ z, φ z • derivEntryC (k + 1) F (t • φ) (Fin.cons z vs)) t := by
    simpa only [zero_add] using exports_hasDerivAt_field_entry (hF.of_le (by simp)) 0 φ vs t
  have hbound (y : TorusSite N) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖derivEntryC 2 F (t • φ) (Fin.cons y xs)‖ ≤ ∑ z, |φ z| * B y z := by
    have hG := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ => (hdiff (Fin.cons y xs) u).hasDerivWithinAt)
      (fun u hu => (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB u ⟨hu.1, hu.2.le⟩ y z) (abs_nonneg _))) t ht
    rw [zero_smul, exports_odd_second_zero hF ho, sub_zero, sub_zero] at hG
    refine hG.trans (mul_le_of_le_one_right ?_ ht.2)
    exact Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans
      (hB 0 ⟨le_rfl, zero_le_one⟩ y z))
  have hn := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := ∑ y, ∑ z, |φ y| * |φ z| * B y z)
    (fun u _ => (hdiff xs u).hasDerivWithinAt)
    (fun u hu => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by
      simp only [norm_smul, Real.norm_eq_abs, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hbound y u ⟨hu.1, hu.2.le⟩) (abs_nonneg _)))
  simpa only [one_smul, zero_smul, derivEntryC, iteratedFDeriv_one_apply,
    xs, Matrix.cons_val_zero, h₁, zero_apply, sub_zero, partialAt] using hn

end Phi44.Proofs
