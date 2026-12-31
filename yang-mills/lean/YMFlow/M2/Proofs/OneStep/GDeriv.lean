module

public import YMFlow.M2.Proofs.OneStep.Lambda
public import YMFlow.M2.Proofs.OneStep.Split
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.OneStep.OneStep12

/-!
# p.onestep, Step 2: the function `G` and its second derivative at the flat field

The termwise derivatives of `G(B) = S̄_{m+1}(exp(sB)) - Σ_h (β')^{1-h} W_{m+1,h}(exp(sB))`, `s = β_m^{-1/2}`
(09:475), are `gDeriv`. At `B = 0` in degree two they are `s²` times the second derivatives of `S̄_{m+1}` and of
the actions at the flat field, so the scalar part of `D²G(0)` is the kernel `kG` of `Lambda.lean`
(`kG_eq_scalarPart`). By the definition of `Ψ` (p.comparison), `G - E[𝓡_m(J_m · + Z_m)]` is `Ψ` plus the
difference of the two functions of Step 1 (`gDeriv_eq`), derivative by derivative.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The termwise derivatives of `G` (09:475) at a coarse field `B` of `ℤ⁴`. -/
@[expose] noncomputable def gDeriv (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {l : ℕ}
    (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  (∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs) -
    ∑ h : Fin (q + 1), betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h) *
      actDeriv (Fd.W (m + 1) h) (F.βs m ^ (-(1 : ℝ) / 2)) B es Xs

/-- The termwise derivatives of the difference of the two functions of Step 1 (09:469):
`½⟨B, K_{m+1}B⟩ + Σ_{j=1}^n β_m^{-j/2} P_j(B) - Σ_h (β')^{1-h} W_{m+1,h}(exp(sB))`, with the polynomials `P_j` of
p.comparison for the data `W_h = W_{m,h}`. -/
@[expose] noncomputable def stepOneDeriv (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (H : HaarChart N) (n : ℕ) {l : ℕ}
    (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  (1 / 2) * quadDeriv (Kseq K.params (m + 1)) B l es Xs +
    ∑ j ∈ Finset.Icc 1 n, F.βs m ^ (-(j : ℝ) / 2) *
      PjDerivZ K H q (Fd.W m 0).kernel (actionForms (Fd.W m)) j B es Xs -
    ∑ h : Fin (q + 1), betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h) *
      actDeriv (Fd.W (m + 1) h) (F.βs m ^ (-(1 : ℝ) / 2)) B es Xs

/-- **`G = Ψ + E[𝓡_m(J_m · + Z_m)] + (difference of Step 1)`** (09:477), derivative by derivative, for `N ≥ 2`. -/
theorem gDeriv_eq (hN : 2 ≤ N) (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (H : HaarChart N) (n : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : MeasureTheory.Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    gDeriv Fd F m hm1 B es Xs =
      PsiDerivZ F m hm1 (Fd.W m) H n P Z B es Xs +
        ∑' p : F.RemIdx m q × (Fin l → Link ℤ),
          remGaussTerm F m hm1.prev (Fd.W m) P Z (Jseq K.params m) B es Xs p.1 p.2 +
        stepOneDeriv Fd F m H n B es Xs := by
  have hk := kernel_eq_Kseq hN Fd m
  unfold gDeriv PsiDerivZ stepOneDeriv
  rw [hk]
  have hp : (Kseq K.params m).prime K.params = Kseq K.params (m + 1) := rfl
  have hj : (Kseq K.params m).jmap K.params = Jseq K.params m := rfl
  rw [hp, hj]
  ring

/-- The terms of `S̄_m(exp(sA))` are those of `S̄_m(exp(A))` at `sA`. -/
theorem sbarTerm_smul (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) (i : F.SbarIdx m) :
    F.sbarTerm m hm s i = fun A => F.sbarTerm m hm 1 i (s • A) := by
  funext A
  rcases i with t | ⟨⟨σ, X⟩, e₀, y⟩ <;> simp only [Flow.sbarTerm, one_smul]

/-- At the flat field the derivatives of order `l` of the terms of `S̄_m(exp(sA))` are `s^l` times those of
`S̄_m(exp(A))`. -/
theorem dirDeriv_sbarTerm_zero (F : Flow K) (m : ℕ) (hm : F.Def m) {s : ℝ} (hs : s ≠ 0) (i : F.SbarIdx m)
    {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    dirDeriv (F.sbarTerm m hm s i) 0 es Xs = s ^ l * dirDeriv (F.sbarTerm m hm 1 i) 0 es Xs := by
  rw [sbarTerm_smul F m hm s i, dirDeriv_comp_smul _ hs, smul_zero]

/-- At the flat field the second derivative of `W(exp(sB))` is `s²` times the Hessian of `W`. -/
theorem actDeriv_zero_two {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj) {s : ℝ} (hs : s ≠ 0)
    (e e' : Link ℤ) (X Y : Lie N) :
    actDeriv W s 0 ![e, e'] ![X, Y] = s ^ 2 * W.hessian e e' X Y := by
  unfold actDeriv
  have h1 : ∀ t : Pt ℤ × Finset (Link ℤ),
      dirDeriv (fun A => W.a t.2 (translate t.1 (expField (s • A)))) 0 ![e, e'] ![X, Y] =
        s ^ 2 * derivForm (YMFlow.Lib.Series.fT W.toLocalTerms t) (shiftLinks t.1 t.2) 2 ![e, e'] ![X, Y] := by
    intro t
    have h := dirDeriv_comp_smul (fun A => W.a t.2 (translate t.1 (expField A))) hs 0 ![e, e'] ![X, Y]
    have hw := YMFlow.Lib.Taylor.dirDeriv_wterm W.toLocalTerms 1 t.1 t.2 e e' X Y
    simp only [one_mul, smul_zero] at h hw
    rw [h, hw]
    rfl
  simp_rw [h1]
  rw [tsum_mul_left, ← YMFlow.Lib.OneStep.coverForm_eq_hessian' W.toLocalTerms e e' X Y,
    YMFlow.Lib.Series.coverForm_apply']

/-- `(β^{-1/2})² = β⁻¹`. -/
theorem rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num [Real.rpow_neg_one]

/-- **The scalar part of `D²G(0)` is `kG`** (09:484). -/
theorem kG_eq_scalarPart (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    kG Fd F m hm1 = scalarPart fun e e' X Y => gDeriv Fd F m hm1 0 ![e, e'] ![X, Y] := by
  have h₀ : 0 < F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  have hs : F.βs m ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h₀ _).ne'
  have hs2 := rpow_neg_half_sq h₀
  funext e e'
  unfold kG gDeriv TorusMoment.sbarKernel scalarPart LocalTerms.kernel scalarPart
  simp only [dirDeriv_sbarTerm_zero F (m + 1) hm1 hs, actDeriv_zero_two _ hs, tsum_mul_left, hs2,
    Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => ?_
    ring

end YMFlow.M2.Proofs.OneStep
