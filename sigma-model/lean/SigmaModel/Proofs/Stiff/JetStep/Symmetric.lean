module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Symmetry of the higher derivatives of a smooth function

A general lemma, used in `ReferenceJetStep` (P2:L2985–3006) for the chart
tensors of a smooth energy. Mathlib states the symmetry of `iteratedFDeriv`
of arbitrary order for analytic functions; here it is proved for `C^n`.
-/

public section

open scoped Topology

namespace SigmaModel.ReferenceJetStep

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem succ_eq {f : E → F} {x : E} {n : ℕ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f x)
    (v : Fin (n + 1) → E) :
    iteratedFDeriv ℝ (n + 1) f x v =
      fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) x (v 0) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by rw [add_comm]; push_cast; rfl)).differentiableAt
      one_ne_zero
  rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hd]

private theorem swap_first {f : E → F} {x : E} {m : ℕ} (hf : ContDiffAt ℝ (m + 2 : ℕ) f x)
    (v : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) f x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x v := by
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (m + 1 : ℕ) f y :=
    (hf.of_le (by exact_mod_cast Nat.le_succ (m + 1))).eventually (by simp)
  have key (w : Fin (m + 2) → E) :
      iteratedFDeriv ℝ (m + 2) f x w =
        fderiv ℝ (fderiv ℝ (fun z => iteratedFDeriv ℝ m f z (Fin.tail (Fin.tail w)))) x
          (w 0) (w 1) := by
    set h := fun z => iteratedFDeriv ℝ m f z (Fin.tail (Fin.tail w)) with hh
    have hC : ContDiffAt ℝ 2 h x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F
        (Fin.tail (Fin.tail w))).contDiff.contDiffAt.comp x
        (hf.iteratedFDeriv_right (m := 2) (by rw [add_comm]; push_cast; rfl))
    have hd : DifferentiableAt ℝ (fderiv ℝ h) x :=
      (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [succ_eq hf]
    have he : (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail w)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ h y (w 1) := by
      filter_upwards [hnear] with y hy
      exact succ_eq hy (Fin.tail w)
    rw [he.fderiv_eq]
    have := fderiv_clm_apply (𝕜 := ℝ) hd (differentiableAt_const (w 1))
    rw [this]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ
      (fun z => iteratedFDeriv ℝ m f z (Fin.tail (Fin.tail v))) x := by
    have hC : ContDiffAt ℝ 2 (fun z => iteratedFDeriv ℝ m f z (Fin.tail (Fin.tail v))) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F
        (Fin.tail (Fin.tail v))).contDiff.contDiffAt.comp x
        (hf.iteratedFDeriv_right (m := 2) (by rw [add_comm]; push_cast; rfl))
    exact hC.isSymmSndFDerivAt (by simp)
  have htail : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail v) := by
    funext i
    simp only [Fin.tail, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
    exact fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
  rw [key (v ∘ Equiv.swap 0 1), key v, htail]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact hsymm.eq _ _

/-- The iterated derivative of a `C^n` function does not change under a permutation of
its `n` directions. -/
theorem iteratedFDeriv_perm {f : E → F} {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero => exact congrArg _ (funext fun i => i.elim0)
  | succ n ih =>
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction generalizing v with
    | one => rfl
    | mul a b _ _ ha hb => exact (hb (v ∘ a)).trans (ha v)
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      cases n with
      | zero => exact i.elim0
      | succ m =>
        induction i using Fin.cases with
        | zero => exact swap_first hf v
        | succ j =>
          have h0 : (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) 0 = v 0 := by
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
            · exact fun h => Fin.succ_ne_zero j.castSucc (by rw [Fin.succ_castSucc]; exact h.symm)
            · exact (Fin.succ_ne_zero _).symm
          have ht : Fin.tail (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) =
              Fin.tail v ∘ Equiv.swap j.castSucc j.succ := by
            funext k
            simp only [Fin.tail, Function.comp_apply]
            rw [← Fin.succ_castSucc, ← (Fin.succ_injective _).swap_apply]
          have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (m + 1 : ℕ) f y :=
            (hf.of_le (by exact_mod_cast Nat.le_succ (m + 1))).eventually (by simp)
          rw [succ_eq hf, succ_eq hf, h0, ht]
          have he : (fun y => iteratedFDeriv ℝ (m + 1) f y
              (Fin.tail v ∘ Equiv.swap j.castSucc j.succ)) =ᶠ[𝓝 x]
              fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail v) := by
            filter_upwards [hnear] with y hy
            exact ih hy _ _
          rw [he.fderiv_eq]

end SigmaModel.ReferenceJetStep
