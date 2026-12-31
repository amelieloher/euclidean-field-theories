module

public import YMFlow.M2.Proofs.Remainder.ZBound
public import YMFlow.M2.Proofs.Remainder.Mx
public import YMFlow.Lib.Misc.PJ3

/-!
# `𝓡_0 = 0`

At the level `0` the terms of `𝓡_0` are the local terms `β W̃_0` and `-β^{1-h} W_{0,h}` (the E-block is
`0`, `E = 0` for Wilson's data). Their differences at `exp(sA)`, `exp(s(A + Σ_l τ_l X_l δ_{e_l}))` (finitely
different fields) sum to zero (`rem0_diff`), so by `zero_of_diff` with the bounds of `locSlice_diff_bound`
(summable by `summable_locBound`) the termwise derivatives of every order `j + 1 ≥ 1` are absolutely
summable with the sum zero.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem finDiff_slice {n : ℕ} (s : ℝ) (A : Field ℤ (Lie N)) (es : Fin n → Link ℤ)
    (Xs : Fin n → Lie N) (τ : Fin n → ℝ) :
    FinDiff (expField (s • A)) (expField (s • (A + ∑ l, τ l • atLink (es l) (Xs l)))) := by
  refine (Set.finite_range es).subset fun e he => ?_
  by_contra hne
  apply he
  have hm : ∀ l, e ≠ es l := fun l hl => hne ⟨l, hl.symm⟩
  simp only [expField, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, atLink, Pi.single_apply, hm,
    if_false, smul_zero, Finset.sum_const_zero, add_zero]

theorem summable_sumElim {α β : Type} {f : α → ℝ} {g : β → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable (Sum.elim f g) :=
  (HasSum.sum (f := Sum.elim f g) hf.hasSum hg.hasSum).summable

section

variable (F : Flow K) (h0 : F.Def 0) {q : ℕ} (Fd : PertFlow K q)

theorem rem0_inl (t : Pt ℤ × Finset (Link ℤ)) (B : Field ℤ (Lie N)) :
    F.remTerm 0 h0 q (Fd.W 0) (Sum.inl t) B =
      F.βs 0 * (wLT F 0 h0).a t.2 (translate t.1 (expField (F.βs 0 ^ (-(1 : ℝ) / 2) • B))) :=
  (congrFun (congrFun (rem_inl F 0 h0 q (Fd.W 0)) t) B).trans (locDecomp_term _ _ _ t B)

theorem rem0_inr_inl (i : Lib.Misc.EIdx F 0) (B : Field ℤ (Lie N)) :
    F.remTerm 0 h0 q (Fd.W 0) (Sum.inr (Sum.inl i)) B = 0 := by
  rw [remTerm_eq, remG_inr_inl, eG_zero]

theorem rem0_inr_inr (h : Fin (q + 1)) (t : Pt ℤ × Finset (Link ℤ)) (B : Field ℤ (Lie N)) :
    F.remTerm 0 h0 q (Fd.W 0) (Sum.inr (Sum.inr (h, t))) B =
      -(F.βs 0 ^ ((1 : ℝ) - h)) *
        (Fd.W 0 h).a t.2 (translate t.1 (expField (F.βs 0 ^ (-(1 : ℝ) / 2) • B))) :=
  (congrFun (congrFun (rem_inr_inr F 0 h0 q (Fd.W 0) h) t) B).trans (locDecomp_term _ _ _ t B)

end

/-- **`𝓡_0 = 0`.** -/
theorem zero (hE : Facts.Calc.ExpBoundsStmt N) (hS : Facts.SU.Stmt N) :
    M2.Remainder.Zero N ε K := by
  intro q Fd F h0 j A es Xs
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE (j + 1)
  have hβ : 3 ≤ F.βs 0 := (F.adm 0 h0).three_le
  set s := F.βs 0 ^ (-(1 : ℝ) / 2) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (by linarith) _
  have hs1 : s ≤ 2 :=
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)).trans (by norm_num)
  set r := ∑ l, ‖Xs l‖
  set β := F.βs 0
  set vL : ℕ → Pt ℤ × Finset (Link ℤ) → ℝ := fun k t =>
    |β| * Mk (j + 1) Cm r s k * (cNorm ((wLT F 0 h0).a t.2) t.2 (j + 1)).toReal * indS t.1 t.2 es
  set vH : ℕ → Fin (q + 1) × (Pt ℤ × Finset (Link ℤ)) → ℝ := fun k p =>
    |-(β ^ ((1 : ℝ) - p.1))| * Mk (j + 1) Cm r s k *
      (cNorm ((Fd.W 0 p.1).a p.2.2) p.2.2 (j + 1)).toReal * indS p.2.1 p.2.2 es
  have sL : ∀ t, (fun τ : Fin (j + 1) → ℝ =>
      F.remTerm 0 h0 q (Fd.W 0) (Sum.inl t) (A + ∑ l, τ l • atLink (es l) (Xs l))) =
      locSlice (wLT F 0 h0) β s t.1 t.2 A es Xs := fun t => funext fun τ => rem0_inl F h0 Fd t _
  have sH : ∀ h t, (fun τ : Fin (j + 1) → ℝ =>
      F.remTerm 0 h0 q (Fd.W 0) (Sum.inr (Sum.inr (h, t))) (A + ∑ l, τ l • atLink (es l) (Xs l))) =
      locSlice (Fd.W 0 h).toLocalTerms (-(β ^ ((1 : ℝ) - h))) s t.1 t.2 A es Xs :=
    fun h t => funext fun τ => rem0_inr_inr F h0 Fd h t _
  refine zero_of_diff (F.remTerm 0 h0 q (Fd.W 0)) A (by omega) es Xs ?_
    (fun k => Sum.elim (vL k) (Sum.elim (fun _ => 0) (vH k))) ?_ ?_ ?_
  · rintro (t | i | ⟨h, t⟩)
    · rw [sL]
      exact locSlice_contDiff hS hC (by omega) _ _ hs0 hs1 _ _ A es Xs
    · simp only [rem0_inr_inl]
      exact contDiff_const
    · rw [sH]
      exact locSlice_contDiff hS hC (by omega) _ _ hs0 hs1 _ _ A es Xs
  · intro k _
    have h1 : Summable (vL k) :=
      summable_locBound (wLT F 0 h0) (|β| * Mk (j + 1) Cm r s k) (j + 1) es
    have h2 : ∀ h : Fin (q + 1), HasSum (fun t => vH k (h, t))
        (∑' t, vH k (h, t)) := fun h =>
      (summable_locBound (Fd.W 0 h).toLocalTerms
        (|-(β ^ ((1 : ℝ) - h))| * Mk (j + 1) Cm r s k) (j + 1) es).hasSum
    exact summable_sumElim h1 (summable_sumElim summable_zero
      (hasSum_fin_prod (f := vH k) h2).summable)
  · rintro k hk (t | i | ⟨h, t⟩) τ
    · have e1 := congrFun (sL t) 0
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at e1
      have e2 : ∀ τ : Fin (j + 1) → ℝ, F.remTerm 0 h0 q (Fd.W 0) (Sum.inl t)
          (A + ∑ l, τ l • atLink (es l) (Xs l)) = locSlice (wLT F 0 h0) β s t.1 t.2 A es Xs τ :=
        fun τ => congrFun (sL t) τ
      simp only [e1, e2]
      exact locSlice_diff_bound hS hC _ _ hs0 hs1 _ _ A es Xs hk τ
    · simp only [rem0_inr_inl, sub_self, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact le_rfl
    · have e1 := congrFun (sH h t) 0
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at e1
      have e2 : ∀ τ : Fin (j + 1) → ℝ, F.remTerm 0 h0 q (Fd.W 0) (Sum.inr (Sum.inr (h, t)))
          (A + ∑ l, τ l • atLink (es l) (Xs l)) =
          locSlice (Fd.W 0 h).toLocalTerms (-(β ^ ((1 : ℝ) - h))) s t.1 t.2 A es Xs τ :=
        fun τ => congrFun (sH h t) τ
      simp only [e1, e2]
      exact locSlice_diff_bound hS hC _ _ hs0 hs1 _ _ A es Xs hk τ
  · intro τ
    simp only [remTerm_eq F 0 h0 q (Fd.W 0)]
    exact rem0_diff Fd F h0 (finDiff_slice _ A es Xs τ)

end YMFlow.M2.Proofs.Remainder
