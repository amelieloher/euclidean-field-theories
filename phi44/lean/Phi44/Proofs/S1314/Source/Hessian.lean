module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The two Taylor bounds using oddness and third derivatives in
Lemma 13.4, paper lines 4613–4617. The derivative along an affine
path is adapted from Proofs/S8b/Exports/GradientTaylor.lean. -/

namespace Phi44.Proofs.Source

variable {N : ℕ} [NeZero N] {H : TorusField N → ℂ} {k : ℕ}

private theorem hasDerivAt_field_entry (hH : ContDiff ℝ (k + 1 : ℕ) H)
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


private theorem odd_second_zero {F : TorusField N → ℂ}
    (hF : ContDiff ℝ 2 F) (ho : ∀ φ, F (-φ) = -F φ) (xs : Fin 2 → TorusSite N) :
    derivEntryC 2 F 0 xs = 0 := by
  let L := -(ContinuousLinearMap.id ℝ (TorusField N))
  have hL (φ : TorusField N) : L φ = -φ := rfl
  have he : F ∘ L = -F := funext ho
  have hc := L.iteratedFDeriv_comp_right hF (0 : TorusField N) le_rfl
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

/-- The Hessian at a point of the segment is bounded by the third
derivatives on the nested segments from zero, using oddness. -/
public theorem odd_hessian_on_segment (hH : ContDiff ℝ 3 H) (ho : ∀ φ, H (-φ) = -H φ)
    (φ δ : TorusField N) (x y : TorusSite N) (B : TorusSite N → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖derivEntryC 3 H (s • (φ + t • δ)) (Fin.cons z ![y, x])‖ ≤ B z) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖derivEntryC 2 H (φ + t • δ) ![y, x]‖ ≤ ∑ z, (|φ z| + |δ z|) * B z := by
  intro t ht
  let ψ := φ + t • δ
  have hn := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s => derivEntryC 2 H (s • ψ) ![y, x])
    (f' := fun s => ∑ z, ψ z • derivEntryC 3 H (s • ψ) (Fin.cons z ![y, x]))
    (C := ∑ z, |ψ z| * B z)
    (fun s _ => (by
      simpa only [zero_add] using hasDerivAt_field_entry (k := 2) (by exact hH) 0 ψ ![y, x] s :
        HasDerivAt (fun s => derivEntryC 2 H (s • ψ) ![y, x])
          (∑ z, ψ z • derivEntryC 3 H (s • ψ) (Fin.cons z ![y, x])) s).hasDerivWithinAt)
    (fun s hs => (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB t ht s ⟨hs.1, hs.2.le⟩ z) (abs_nonneg _)))
  rw [zero_smul, one_smul, odd_second_zero (hH.of_le (by norm_num)) ho, sub_zero] at hn
  refine hn.trans (Finset.sum_le_sum fun z _ => ?_)
  have hz : 0 ≤ B z := (norm_nonneg _).trans (hB t ht 0 ⟨le_rfl, zero_le_one⟩ z)
  apply mul_le_mul_of_nonneg_right _ hz
  change |φ z + t * δ z| ≤ _
  exact (abs_add_le ..).trans (by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) ht.2) _)

/-- The change of one gradient entry is bounded by the sum of the
Hessian bounds times the coordinate displacements. -/
public theorem gradient_difference_of_hessian (hH : ContDiff ℝ 2 H)
    (φ δ : TorusField N) (x : TorusSite N) (B : TorusSite N → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, ‖derivEntryC 2 H (φ + t • δ) ![y, x]‖ ≤ B y) :
    ‖partialAt H x (φ + δ) - partialAt H x φ‖ ≤ ∑ y, |δ y| * B y := by
  let xs : Fin 1 → TorusSite N := ![x]
  have hxs (y : TorusSite N) : Fin.cons y xs = ![y, x] := by
    funext j
    fin_cases j <;> rfl
  have hn := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hasDerivAt_field_entry (k := 1) hH φ δ xs t).hasDerivWithinAt)
    (fun t ht => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by
      rw [norm_smul, Real.norm_eq_abs, hxs]
      exact mul_le_mul_of_nonneg_left (hB t ⟨ht.1, ht.2.le⟩ y) (abs_nonneg _)))
  simpa only [one_smul, zero_smul, add_zero, derivEntryC, iteratedFDeriv_one_apply,
    xs, Matrix.cons_val_zero, partialAt] using hn

end Phi44.Proofs.Source
