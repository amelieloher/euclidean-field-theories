module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-!
# Symmetry of the iterated derivative of a `C^n` function (helper)

Mathlib has the symmetry of the second derivative of a `C²` function and of every iterated derivative
of an analytic function. The proof of Statement 2.20 needs it for `C^n` functions: the iterated
derivative `D^n f(x)` is invariant under every permutation of its arguments. Induction on `n`, the
adjacent transpositions generate the permutations.
-/

public section

namespace YMFlow.M1.Lowest

open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `y ↦ g y a` for a function `g` with values in the continuous linear maps. -/
theorem fderiv_apply_const {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : E → F →L[ℝ] H} {x : E}
    (hg : DifferentiableAt ℝ g x) (a : F) (u : E) :
    fderiv ℝ (fun y => g y a) x u = fderiv ℝ g x u a := by
  have h := (ContinuousLinearMap.apply ℝ H a).hasFDerivAt.comp x hg.hasFDerivAt
  exact congrArg (fun L => L u) h.fderiv

/-- The derivative of `y ↦ g y w` for a function `g` with values in the multilinear maps. -/
theorem fderiv_multi_apply {n : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G} {x : E}
    (hg : DifferentiableAt ℝ g x) (w : Fin n → E) (u : E) :
    fderiv ℝ (fun y => g y w) x u = fderiv ℝ g x u w := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) G w).hasFDerivAt.comp x
    hg.hasFDerivAt
  exact congrArg (fun L => L u) h.fderiv

/-- The second step of the recursion: `D^{m+2} f x v = D²(D^m f) x (v 0) (v 1) (tail (tail v))`. -/
theorem iteratedFDeriv_add_two_apply {m : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {x : E} (hf : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) f x) (v : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) f x v =
      fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x (v 0) (v 1) (Fin.tail (Fin.tail v)) := by
  have hg : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ m f) x :=
    hf.iteratedFDeriv_right (by norm_cast; omega)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x :=
    (hg.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_cast)
  have hg0 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt (by norm_cast)
  have hg2 : DifferentiableAt ℝ (fun y => fderiv ℝ (iteratedFDeriv ℝ m f) y (v 1)) x :=
    hg1.clm_apply (differentiableAt_const _)
  rw [iteratedFDeriv_succ_apply_left, ← fderiv_multi_apply hg0]
  have : (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail v)) =
      fun y => fderiv ℝ (iteratedFDeriv ℝ m f) y (v 1) (Fin.tail (Fin.tail v)) := rfl
  rw [this, fderiv_multi_apply hg2, fderiv_apply_const hg1]

/-- Swapping the first two arguments of `D^{m+2} f x`. -/
theorem iteratedFDeriv_swap_zero_one {m : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {x : E} (hf : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) f x) (v : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) f x
      (v ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ (0 : Fin (m + 1)))) =
      iteratedFDeriv ℝ (m + 2) f x v := by
  have hg : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ m f) x :=
    hf.iteratedFDeriv_right (by norm_cast; omega)
  have hsym := (hg.isSymmSndFDerivAt (by simp)).eq
  rw [iteratedFDeriv_add_two_apply hf, iteratedFDeriv_add_two_apply hf]
  have h0 : (v ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ (0 : Fin (m + 1)))) 0 = v 1 := by
    simp
  have h1 : (v ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ (0 : Fin (m + 1)))) 1 = v 0 := by
    simp
  have h2 : Fin.tail (Fin.tail (v ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1)))
      (Fin.succ (0 : Fin (m + 1))))) = Fin.tail (Fin.tail v) := by
    funext i
    simp only [Fin.tail, Function.comp]
    congr 1
  rw [h0, h1, h2, hsym]

/-- The iterated derivative of a `C^n` function at a point is invariant under the permutations of
its arguments. -/
theorem iteratedFDeriv_comp_perm : ∀ (n : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) (x : E), ContDiffAt ℝ (n : WithTop ℕ∞) f x → ∀ (σ : Equiv.Perm (Fin n))
    (v : Fin n → E), iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v
  | 0, G, _, _, f, x, _, σ, v => by
      congr 1
      funext i
      exact i.elim0
  | n + 1, G, _, _, f, x, hf, σ, v => by
      have hmem : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hmem using Submonoid.closure_induction generalizing v with
      | one => rfl
      | mul a b _ _ ha hb =>
        have : v ∘ ⇑(a * b) = (v ∘ ⇑a) ∘ ⇑b := rfl
        rw [this, hb, ha]
      | mem s hs =>
        obtain ⟨j, rfl⟩ := hs
        cases n with
        | zero => exact j.elim0
        | succ m =>
          refine Fin.cases ?_ (fun j' => ?_) j
          · exact iteratedFDeriv_swap_zero_one hf v
          · have hs : ∀ i : Fin (m + 1), (Equiv.swap (Fin.castSucc j'.succ) (Fin.succ j'.succ)) i.succ =
                (Equiv.swap j'.castSucc j'.succ i).succ := by
              intro i
              rw [← Fin.succ_castSucc]
              exact Fin.succ_injective _ |>.swap_apply _ _ _
            have h0 : (Equiv.swap (Fin.castSucc j'.succ) (Fin.succ j'.succ)) 0 = 0 := by
              refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff, Fin.val_succ]
            have htail : Fin.tail (v ∘ ⇑(Equiv.swap (Fin.castSucc j'.succ) (Fin.succ j'.succ))) =
                Fin.tail v ∘ ⇑(Equiv.swap j'.castSucc j'.succ) := by
              funext i
              show v ((Equiv.swap (Fin.castSucc j'.succ) (Fin.succ j'.succ)) i.succ) =
                v ((Equiv.swap j'.castSucc j'.succ i).succ)
              rw [hs i]
            have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f y := by
              filter_upwards [hf.eventually (by simp)] with y hy
              exact hy.of_le (by norm_cast; omega)
            have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
              (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt
                (by norm_cast)
            rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
            simp only [Function.comp_apply, h0, htail]
            rw [← fderiv_multi_apply hdiff, ← fderiv_multi_apply hdiff]
            congr 1
            refine Filter.EventuallyEq.fderiv_eq ?_
            filter_upwards [hev] with y hy
            exact iteratedFDeriv_comp_perm (m + 1) f y hy _ _

end YMFlow.M1.Lowest
