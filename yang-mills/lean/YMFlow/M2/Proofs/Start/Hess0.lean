module

public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.OneStep.OneStep12

/-!
# l.start: second derivatives at `A = 0` of a block of local terms

For a family of local terms `W` (Core `LocalTerms`), a coefficient `κ` and a scale `s`, the terms
`A ↦ κ a_X(θ_x exp(sA))`, `(x, X) ∈ ℤ⁴ × Finset`: at `A = 0` the second derivative of a term is
`κ s² D²(a_X ∘ θ_x)(1)` (Lib `dirDeriv_wterm`), these converge absolutely (Lib `coverFormSummable`), and their
sum is `κ s²` times the second derivative `W.hessian` at the flat field (Lib `coverForm_eq_hessian'`; Step 2
of the proof of l.start).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A derivative at `0` of `A ↦ f(sA)` is that of `f` in the directions `s X_i`. -/
theorem dirDeriv_comp_smul (f : Field ℤ (Lie N) → ℝ) (s : ℝ) {j : ℕ} (es : Fin j → Link ℤ)
    (Xs : Fin j → Lie N) :
    dirDeriv (fun A => f (s • A)) 0 es Xs = dirDeriv f 0 es (fun i => s • Xs i) := by
  unfold dirDeriv
  have h : (fun t : Fin j → ℝ => (fun A => f (s • A)) (0 + ∑ i, t i • atLink (es i) (Xs i))) =
      fun t => f (0 + ∑ i, t i • atLink (es i) (s • Xs i)) := by
    funext t
    simp only [zero_add, Finset.smul_sum, atLink, Pi.single_smul, smul_comm s]
  rw [h]

/-- The second derivative at `0` of one local term. -/
theorem dirDeriv_loc_zero (W : LocalTerms N c Cj) (κ s : ℝ) (t : Pt ℤ × Finset (Link ℤ))
    (e e' : Link ℤ) (X X' : Lie N) :
    dirDeriv (fun A => κ * W.a t.2 (translate t.1 (expField (s • A)))) 0 ![e, e'] ![X, X'] =
      κ * s ^ 2 * derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 ![e, e']
        ![X, X'] := by
  rw [dirDeriv_comp_smul (fun A => κ * W.a t.2 (translate t.1 (expField A)))]
  have h2 : (fun i => s • (![X, X'] : Fin 2 → Lie N) i) = ![s • X, s • X'] := by
    funext i; fin_cases i <;> rfl
  rw [h2, YMFlow.Lib.Taylor.dirDeriv_wterm W κ t.1 t.2 e e' (s • X) (s • X')]
  have h3 : (![s • X, s • X'] : Fin 2 → Lie N) = fun i => s • (![X, X'] : Fin 2 → Lie N) i := h2.symm
  rw [h3, ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- The second derivatives at `0` of the terms of a block are absolutely summable. -/
theorem summable_dirDeriv_loc_zero (W : LocalTerms N c Cj) (κ s : ℝ) (e e' : Link ℤ) (X X' : Lie N) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      dirDeriv (fun A => κ * W.a t.2 (translate t.1 (expField (s • A)))) 0 ![e, e'] ![X, X'] := by
  have hs := YMFlow.Lib.OneStep.coverFormSummable W 2 one_le_two ![e, e']
  have hn : Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      ‖derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 ![e, e']‖ := hs
  have hb : ∀ t : Pt ℤ × Finset (Link ℤ),
      ‖κ * s ^ 2 * derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 ![e, e']
        ![X, X']‖ ≤ ‖κ * s ^ 2‖ * (‖derivForm (fun U => W.a t.2 (translate t.1 U))
          (shiftLinks t.1 t.2) 2 ![e, e']‖ * ∏ i, ‖(![X, X'] : Fin 2 → Lie N) i‖) := fun t => by
    rw [norm_mul]
    gcongr
    exact ContinuousMultilinearMap.le_opNorm _ _
  refine Summable.of_norm_bounded ((hn.mul_right (∏ i, ‖(![X, X'] : Fin 2 → Lie N) i‖)).mul_left
    ‖κ * s ^ 2‖) fun t => ?_
  rw [dirDeriv_loc_zero]
  exact hb t

/-- **The block at `0`**: `Σ_{(x,X)} D²(κ a_X(θ_x exp(sA)))(0)(e, e')[X, X'] = κ s² W''(e, e')[X, X']`. -/
theorem tsum_dirDeriv_loc_zero (W : LocalTerms N c Cj) (κ s : ℝ) (e e' : Link ℤ) (X X' : Lie N) :
    ∑' t : Pt ℤ × Finset (Link ℤ),
        dirDeriv (fun A => κ * W.a t.2 (translate t.1 (expField (s • A)))) 0 ![e, e'] ![X, X'] =
      κ * s ^ 2 * W.hessian e e' X X' := by
  simp only [dirDeriv_loc_zero]
  rw [tsum_mul_left, ← YMFlow.Lib.OneStep.coverForm_apply one_le_two
    (YMFlow.Lib.OneStep.coverFormSummable W 2 one_le_two ![e, e']),
    YMFlow.Lib.OneStep.coverForm_eq_hessian']

end YMFlow.M2.Proofs.Start
