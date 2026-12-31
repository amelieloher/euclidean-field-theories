module

public import YMFlow.M2.Statements.Common
public import YMFlow.Lib.SUChart.SUChart06

/-!
# p.onestep for `N < 2`

For `N ≤ 1` the Lie algebra `su(N)` is `0` (`YMFlow.Lib.SUChart.subsingleton_lie`): every field of `ℤ⁴` is
`0`, every function of the fields is constant, its derivatives of order `≥ 1` vanish, and the basis of the
Lie algebra is empty, so the norm (e.norm) of every function is `0`. The conclusion of p.onestep holds
with the constant `0`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2 MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The slice of a function of the fields is constant when the Lie algebra is `0`. -/
private theorem slice_const [Subsingleton (Lie N)] (f : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) {k : ℕ}
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    (fun t : Fin k → ℝ => f (A + ∑ i, t i • atLink (es i) (Xs i))) = fun _ => f A :=
  funext fun _ => congrArg f (Subsingleton.elim _ _)

private theorem smoothSlicesAt_of_sub [Subsingleton (Lie N)] (j : ℕ) (f : Field ℤ (Lie N) → ℝ)
    (A : Field ℤ (Lie N)) : SmoothSlicesAt j f A := fun k es Xs => by
  rw [slice_const f A es Xs]
  exact contDiffAt_const

private theorem dirDeriv_of_sub [Subsingleton (Lie N)] (f : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N))
    {k : ℕ} (hk : k ≠ 0) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) : dirDeriv f A es Xs = 0 := by
  unfold dirDeriv
  rw [slice_const f A es Xs, iteratedFDeriv_const_of_ne hk]
  rfl

private theorem isEmpty_lieIdx [Subsingleton (Lie N)] : IsEmpty (LieIdx N) := by
  have h : Module.finrank ℝ (Lie N) = 0 := Module.finrank_zero_of_subsingleton
  unfold LieIdx
  rw [h]
  infer_instance

/-- **p.onestep for `N < 2`**: the conclusion holds with the constant `0`. -/
theorem onestep_small (hN : N < 2) (Fd : PertFlow K q) {u : ℝ} (hu : 1 / 2 ≤ u) :
    OnestepOfOrder K q Fd.a Fd.W (u + 1 / 2) := by
  haveI := YMFlow.Lib.SUChart.subsingleton_lie hN
  haveI : IsEmpty (LieIdx N) := isEmpty_lieIdx
  refine ⟨by linarith, fun D _ ε₁ _ => ⟨0, fun F m hm1 Ω₀ _ P Z _ => ⟨?_, ?_⟩⟩⟩
  · intro B _ j _ es Xs
    have hB : ∀ f, B f = 0 := fun f => Subsingleton.elim _ _
    have hd : ∀ (g : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (e' : Fin (j + 1) → Link ℤ),
        dirDeriv g A e' Xs = 0 := fun g A e' => dirDeriv_of_sub g A (Nat.succ_ne_zero j) e' Xs
    refine ⟨fun i => smoothSlicesAt_of_sub 3 _ _, ?_, fun e => ?_, fun e => ?_,
      fun i ω => smoothSlicesAt_of_sub 3 _ _, fun i e' => ?_, ?_, ?_⟩
    · simp only [hd, abs_zero]
      exact summable_zero
    · simp only [hB, smul_zero, norm_zero]
      exact summable_zero
    · simp only [hB, norm_zero, mul_zero]
      exact summable_zero
    · simp only [hd]
      exact integrable_zero _ _ _
    · simp only [remGaussTerm, hd, integral_zero, mul_zero, abs_zero]
      exact summable_zero
    · simp only [hd, mul_zero, abs_zero, integral_zero]
      exact summable_zero
  · have hc : ∀ (j : ℕ) (B : Field ℤ (Lie N)) (es : Fin (j + 1) → Link ℤ),
        coordDerivMax (fun Xs => onestepDerivZ F m hm1 q Fd.a Fd.W P Z B es Xs) = 0 := fun j B es => by
      unfold coordDerivMax
      exact iSup_of_empty _
    refine le_trans (le_of_eq ?_) zero_le
    unfold normDOf
    simp [hc]

end YMFlow.M2.Proofs.OneStep
