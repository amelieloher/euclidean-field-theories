module

public import SigmaModel.Statements.Bg.Lp.DifferenceDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Divided differences on a time cube

`DividedDifference.proof` bounds the approximation in L3004–L3006 and L3017–L3021.


-/

public section

open BigOperators

namespace SigmaModel.Bg

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

private theorem mixedDifferenceBound (t : ℝ) (ht : 0 ≤ t) (r : ℕ) :
    ∀ (g : V → E) (m : Fin r → V) (x : V) (c : E) (M : ℝ),
    ContDiff ℝ r g →
    (∀ s : Fin r → ℝ, (∀ j, s j ∈ Set.Icc 0 t) →
      ‖iteratedFDeriv ℝ r g (x + ∑ j, s j • m j) m - c‖ ≤ M) →
    ‖(∑ σ : Fin r → Bool, (∏ j, if σ j then (1 : ℝ) else -1) •
      g (x + ∑ j, (if σ j then t else 0) • m j)) - t ^ r • c‖ ≤ M * t ^ r := by
  induction r with
  | zero =>
    intro g m x c M _ h
    simpa using h 0 (fun j => j.elim0)
  | succ r ih =>
    intro g m x c M hg h
    have hsplit : (∑ σ : Fin (r + 1) → Bool, (∏ j, if σ j then (1 : ℝ) else -1) •
        g (x + ∑ j, (if σ j then t else 0) • m j)) =
        ∑ σ : Fin r → Bool, (∏ j, if σ j then (1 : ℝ) else -1) •
          (fun y => g (y + t • m 0) - g y)
            (x + ∑ j, (if σ j then t else 0) • Fin.tail m j) := by
      rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.tail, ite_true, Bool.false_eq_true, ite_false, one_mul, zero_smul,
        zero_add, neg_mul, neg_smul, smul_sub]
      rw [sub_eq_add_neg]
      congr 3
      abel
    rw [hsplit, pow_succ, mul_smul, ← mul_assoc, mul_right_comm]
    have hr : (r : WithTop ℕ∞) ≤ ((r + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ r
    have hg' : ContDiff ℝ r g := hg.of_le hr
    refine ih _ _ x (t • c) (M * t)
      (ContDiff.sub (ContDiff.comp hg' (ContDiff.add contDiff_id contDiff_const)) hg') ?_
    intro s hs
    set y := x + ∑ j, s j • Fin.tail m j with hy
    have hsub : iteratedFDeriv ℝ r (fun y => g (y + t • m 0) - g y) y (Fin.tail m) =
        iteratedFDeriv ℝ r g (y + t • m 0) (Fin.tail m) - iteratedFDeriv ℝ r g y (Fin.tail m) := by
      have h1 : ContDiff ℝ r fun y => g (y + t • m 0) := hg'.comp (contDiff_id.add contDiff_const)
      have h2 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := r) (x := y) h1.contDiffAt hg'.contDiffAt
      have h3 : (fun y => g (y + t • m 0) - g y) = (fun y => g (y + t • m 0)) - g := rfl
      rw [h3, h2, iteratedFDeriv_comp_add_right]
      rfl
    have hd : ∀ u : ℝ, HasDerivAt
        (fun u => iteratedFDeriv ℝ r g (y + u • m 0) (Fin.tail m) - u • c)
        (iteratedFDeriv ℝ (r + 1) g (y + u • m 0) m - c) u := by
      intro u
      have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ r g) (y + u • m 0) :=
        (hg.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self r)) _
      have h2 : HasDerivAt (fun u : ℝ => y + u • m 0) (m 0) u := by
        simpa using ((hasDerivAt_id u).smul_const (m 0)).const_add y
      have h3 := h1.hasFDerivAt.comp_hasDerivAt u h2
      have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V) E
        (Fin.tail m)).hasFDerivAt.comp_hasDerivAt u h3
      have h5 := h4.sub ((hasDerivAt_id u).smul_const c)
      rw [iteratedFDeriv_succ_apply_left]
      exact h5.congr_deriv (by simp)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (C := M)
      (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => by
        have h1 := h (Fin.cons u s) (fun j => by
          refine Fin.cases ?_ (fun i => ?_) j
          · exact ⟨hu.1, hu.2.le⟩
          · exact hs i)
        have h2 : x + ∑ j, (Fin.cons u s : Fin (r + 1) → ℝ) j • m j = y + u • m 0 := by
          rw [Fin.sum_univ_succ, hy]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
          abel
        rwa [h2] at h1) t ⟨ht, le_rfl⟩
    change ‖iteratedFDeriv ℝ r (fun y => g (y + t • m 0) - g y) y (Fin.tail m) -
      t • c‖ ≤ M * t
    rw [hsub]
    simpa [sub_right_comm] using hmv

theorem DividedDifference.proof : DividedDifference.Stmt := by
  intro E _ _ r t B f ht _ hf e D hD
  have hcube : ∀ s : Fin r → ℝ, (∑ j, s j • e j) = s := fun s => by
    ext i
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hDd : Differentiable ℝ D := by
    have h1 : Differentiable ℝ (iteratedFDeriv ℝ r f) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self r)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin r → ℝ) E e).differentiable.comp h1
  have hosc : ∀ a : Fin r → ℝ, (∀ j, a j ∈ Set.Icc 0 t) → ‖D a - D 0‖ ≤ r * B * t := by
    intro a ha
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => D (u • a)) (fderiv ℝ D (u • a) a) u := fun u => by
      have h2 : HasDerivAt (fun u : ℝ => u • a) a u := by
        simpa using (hasDerivAt_id u).smul_const a
      exact (hDd _).hasFDerivAt.comp_hasDerivAt u h2
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (C := r * B * t)
      (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => by
        have hmem : u • a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t) :=
          ⟨fun j => mul_nonneg hu.1 (ha j).1, fun j => by
            have := mul_le_mul hu.2.le (ha j).2 (ha j).1 zero_le_one
            simpa using this⟩
        have h1 : fderiv ℝ D (u • a) a = ∑ j, a j • fderiv ℝ D (u • a) (e j) := by
          have h3 := congrArg (fderiv ℝ D (u • a)) (hcube a)
          rw [map_sum] at h3
          simpa only [map_smul] using h3.symm
        rw [h1]
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _j : Fin r, t * B := Finset.sum_le_sum fun j _ => by
              rw [norm_smul, Real.norm_of_nonneg (ha j).1]
              exact mul_le_mul (ha j).2 (hD _ hmem j) (norm_nonneg _) ht.le
          _ = _ := by
            simp
            ring) 1 ⟨zero_le_one, le_rfl⟩
    simpa using hmv
  have hr : (r : WithTop ℕ∞) ≤ ((r + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ r
  have h := mixedDifferenceBound t ht.le r f e 0 (D 0) (r * B * t) (hf.of_le hr) (fun s hs => by
    rw [zero_add, hcube]; exact hosc s hs)
  simpa only [zero_add, hcube] using h

end SigmaModel.Bg
