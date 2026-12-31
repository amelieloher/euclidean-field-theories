module

public import YMFlow.M1.Proofs.Taylor.Act3
public import YMFlow.M1.Proofs.Taylor.Quad
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Taylor.Taylor03

/-!
# Taylor's formula along a ray for `A ↦ W^Λ(exp(sA))` (for Statement 6.5)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ}

/-- `Dg(A)[X δ_e] - D²g(0)[A, X δ_e]` is of order `r²` times the bound of the third derivatives. -/
theorem taylor_field {L : ℕ+} (g : Field (Torus L) (Lie N) → ℝ) (hg : ContDiff ℝ 3 g)
    (hg0 : fderiv ℝ g 0 = 0) (Cc : ℝ)
    (h3 : ∀ (y : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (Xs : Fin 3 → Lie N),
      (∀ i, ‖Xs i‖ ≤ 1) → ∑ es : Fin 2 → Link (Torus L),
        |iteratedFDeriv ℝ 3 g y (fun i => atLink ((Fin.cons e₁ es : Fin 3 → Link (Torus L)) i) (Xs i))| ≤ Cc)
    (A : Field (Torus L) (Lie N)) {r : ℝ} (hA : ∀ e, ‖A e‖ ≤ r) (e : Link (Torus L)) (X : Lie N)
    (hX : ‖X‖ ≤ 1) :
    |fderiv ℝ g A (atLink e X) - iteratedFDeriv ℝ 2 g 0 ![A, atLink e X]| ≤
      (Module.finrank ℝ (Lie N) : ℝ) ^ 2 * r ^ 2 * Cc := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ 1 g (t • A) ![atLink e X])
      (iteratedFDeriv ℝ 2 g (t • A) ![A, atLink e X]) t := fun t => by
    have := Lib.Taylor.hasDerivAt_iter hg 1 (by norm_num) A ![atLink e X] t
    convert this using 2
    funext i; fin_cases i <;> rfl
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ 2 g (t • A) ![A, atLink e X])
      (iteratedFDeriv ℝ 3 g (t • A) ![A, A, atLink e X]) t := fun t => by
    have := Lib.Taylor.hasDerivAt_iter hg 2 (by norm_num) A ![A, atLink e X] t
    convert this using 2
    funext i; fin_cases i <;> rfl
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedFDeriv ℝ 3 g (t • A) ![A, A, atLink e X]| ≤
      (Module.finrank ℝ (Lie N) : ℝ) ^ 2 * r ^ 2 * Cc := by
    intro t _
    rw [Lib.Misc.iter3_rot hg]
    exact third_bound g Cc h3 (t • A) A hA e X hX
  have := taylor_two (fun t _ => h1 t) (fun t _ => h2 t) hM
  simpa [iteratedFDeriv_one_apply, hg0] using this

end YMFlow.M1.Taylor
