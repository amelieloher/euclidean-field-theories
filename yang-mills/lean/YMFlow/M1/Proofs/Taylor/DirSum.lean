module
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linearity of `dirDeriv` (for Statement 6.5)

`dirDeriv` of a sum, difference or constant, for functions which are `C^j` at the field.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)]

theorem slice_contDiff {j : ℕ} (A : Field R (Lie N)) (es : Fin j → Link R) (Xs : Fin j → Lie N) :
    ContDiff ℝ ⊤ (fun t : Fin j → ℝ => A + ∑ i, t i • atLink (es i) (Xs i)) := by
  refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
  exact (contDiff_apply ℝ ℝ i).smul contDiff_const

theorem slice_contDiffAt {j : ℕ} {F : Field R (Lie N) → ℝ} {A : Field R (Lie N)}
    (es : Fin j → Link R) (Xs : Fin j → Lie N) {n : ℕ} (hF : ContDiffAt ℝ n F A) :
    ContDiffAt ℝ n (fun t : Fin j → ℝ => F (A + ∑ i, t i • atLink (es i) (Xs i))) 0 := by
  have h0 : A + ∑ i, (0 : Fin j → ℝ) i • atLink (es i) (Xs i) = A := by simp
  have h1 : ContDiffAt ℝ n F (A + ∑ i, (0 : Fin j → ℝ) i • atLink (es i) (Xs i)) := by rw [h0]; exact hF
  exact ContDiffAt.comp (g := F) (f := fun t : Fin j → ℝ => A + ∑ i, t i • atLink (es i) (Xs i))
    (0 : Fin j → ℝ) h1 ((slice_contDiff A es Xs).of_le (by exact_mod_cast le_top)).contDiffAt

theorem dirDeriv_sum {j : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Field R (Lie N) → ℝ)
    (A : Field R (Lie N)) (es : Fin j → Link R) (Xs : Fin j → Lie N)
    (h : ∀ i ∈ s, ContDiffAt ℝ j (F i) A) :
    dirDeriv (fun A' => ∑ i ∈ s, F i A') A es Xs = ∑ i ∈ s, dirDeriv (F i) A es Xs := by
  have h' : ∀ i ∈ s, ContDiffAt ℝ j (fun t : Fin j → ℝ => F i (A + ∑ k, t k • atLink (es k) (Xs k))) 0 :=
    fun i hi => slice_contDiffAt es Xs (h i hi)
  have e := iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (u := s) (n := j) (x := (0 : Fin j → ℝ))
    (f := fun i (t : Fin j → ℝ) => F i (A + ∑ k, t k • atLink (es k) (Xs k))) h'
  unfold dirDeriv
  refine (congrArg (fun L => L (fun i => Pi.single i 1)) e).trans ?_
  simp only [sum_apply]

theorem dirDeriv_sub {j : ℕ} {F G : Field R (Lie N) → ℝ} {A : Field R (Lie N)} (es : Fin j → Link R)
    (Xs : Fin j → Lie N) (hF : ContDiffAt ℝ j F A) (hG : ContDiffAt ℝ j G A) :
    dirDeriv (fun A' => F A' - G A') A es Xs = dirDeriv F A es Xs - dirDeriv G A es Xs := by
  unfold dirDeriv
  rw [fun_iteratedFDeriv_sub_apply (slice_contDiffAt es Xs hF) (slice_contDiffAt es Xs hG)]
  rfl

theorem dirDeriv_add {j : ℕ} {F G : Field R (Lie N) → ℝ} {A : Field R (Lie N)} (es : Fin j → Link R)
    (Xs : Fin j → Lie N) (hF : ContDiffAt ℝ j F A) (hG : ContDiffAt ℝ j G A) :
    dirDeriv (fun A' => F A' + G A') A es Xs = dirDeriv F A es Xs + dirDeriv G A es Xs := by
  unfold dirDeriv
  rw [fun_iteratedFDeriv_add_apply (slice_contDiffAt es Xs hF) (slice_contDiffAt es Xs hG)]
  rfl

omit [Fintype (Link R)] in
theorem dirDeriv_const {j : ℕ} (hj : j ≠ 0) (c : ℝ) (A : Field R (Lie N)) (es : Fin j → Link R)
    (Xs : Fin j → Lie N) : dirDeriv (fun _ : Field R (Lie N) => c) A es Xs = 0 := by
  unfold dirDeriv
  rw [iteratedFDeriv_const_of_ne hj]
  rfl

end YMFlow.M1.Taylor
