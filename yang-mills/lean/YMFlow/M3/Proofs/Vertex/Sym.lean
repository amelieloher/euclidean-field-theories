module

public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Ward.PI1

/-!
# l.vertex, helper: the exact symmetries of `Φ'''` at every `t`

`Φ'''_{e+u} = Φ'''_e` (magnetic translations, with the constant gauge transformation `exp(rX)`), `Φ'''_{e∘σ}(Y∘σ) = Φ'''_e(Y)`
and `Φ'''_{ιe} = -Φ'''_e`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## The constant gauge transformation `exp(rX)` -/

/-! ## Translations -/

/-! ## Permutations of the slots -/

theorem dirDeriv_tTerm_perm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    {k : ℕ} (σ : Equiv.Perm (Fin k)) (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    dirDeriv (Lib.Taylor.tTerm W X t p) 0 (es ∘ σ) (Ys ∘ σ) = dirDeriv (Lib.Taylor.tTerm W X t p) 0 es Ys := by
  rw [← Lib.Taylor.dD_ofFn_dirDeriv, ← Lib.Taylor.dD_ofFn_dirDeriv]
  refine Lib.Taylor.dD_perm _ ?_ _ (Lib.Taylor.term_SmL W X t p _ _)
  exact Equiv.Perm.ofFn_comp_perm σ fun i => (es i, Ys i)

theorem centre3_perm (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → Link ℤ) : centre3 (e ∘ σ) = centre3 e := by
  unfold centre3
  rw [← Equiv.sum_comp σ fun b => midpt (e b)]
  rfl

/-- **`Φ'''_{e∘σ}(Y∘σ) = Φ'''_e(Y)`.** -/
theorem Phi3_perm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → Link ℤ)
    (Y : Fin 3 → Lie N) : Phi3 W X t (e ∘ σ) (Y ∘ σ) = Phi3 W X t e Y := by
  rw [Lib.Ward.Phi3_eq, Lib.Ward.Phi3_eq, centre3_perm]
  unfold transDerivW
  exact tsum_congr fun p => dirDeriv_tTerm_perm W X t p σ e
    (fun b => matAct (Upsilon X t (midpt (e b)) (centre3 e)) (Y b))

/-! ## The inversion -/

theorem midpt_linkInv (e : Link ℤ) : midpt (Lib.Torus.flipLink e) = -midpt e := by
  funext k
  simp only [midpt, Lib.Torus.flipLink, ptR, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_sub, Int.cast_neg, Lib.Torus.unit_apply', Pi.single_apply]
  split_ifs <;> ring

theorem centre3_linkInv (e : Fin 3 → Link ℤ) : centre3 (fun m => Lib.Torus.flipLink (e m)) = -centre3 e := by
  simp only [centre3, midpt_linkInv, Finset.sum_neg_distrib, smul_neg]

/-- **`Φ'''_{ιe}(t) = -Φ'''_e(t)`.** -/
theorem Phi3_linkInv (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) :
    Phi3 W.toLocalTerms X t (fun m => Lib.Torus.flipLink (e m)) Y = -Phi3 W.toLocalTerms X t e Y := by
  rw [Lib.Ward.Phi3_eq, Lib.Ward.Phi3_eq, Lib.Taylor.transDerivW_linkInv, centre3_linkInv]
  congr 2
  funext m
  rw [midpt_linkInv, Lib.SUChart.Upsilon_eq_Ex, Lib.SUChart.Upsilon_eq_Ex]
  congr 2
  simp only [Pi.neg_apply]
  ring

end YMFlow.M3.Proofs.Vertex
