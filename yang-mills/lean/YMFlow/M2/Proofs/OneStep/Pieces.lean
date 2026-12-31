module

public import YMFlow.M2.Proofs.OneStep.NormBound
public import YMFlow.M2.Proofs.OneStep.Summ

/-!
# p.onestep, Step 3: (e.onestep) is `Ψ` plus the difference of Step 1 plus (e.coefficientchange)

At a field where the termwise derivatives of `S̄_{m+1}(exp(sB))` and of the actions `W_{m+1,h}(exp(sB))`
converge, the derivatives of (e.onestep) are those of `Ψ` (p.comparison with `n` polynomials), plus those of
the difference of the two functions of Step 1 (`stepOneDeriv`, 09:467-471), plus those of
(e.coefficientchange) (`stepThreeDeriv`, 09:489-493). The termwise derivatives of the actions converge at the
fields of the norm, since they are, up to constant factors, terms of `𝓡_{m+1}` at `rB`, `r = (β_{m+1}/β_m)^{1/2}`
(`actTerm_summable`, from the remainders of order `u` at the level `m + 1`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The termwise derivatives of (e.coefficientchange) (09:492):
`Σ_h ((β')^{1-h} - β_{m+1}^{1-h}) W_{m+1,h}(exp(sB)) + (λ_m/2)⟨B, K_{m+1}B⟩`. -/
@[expose] noncomputable def stepThreeDeriv (Fd : PertFlow K q) (F : Flow K) (m : ℕ) {l : ℕ}
    (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  ∑ h : Fin (q + 1), (betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h) - F.βs (m + 1) ^ ((1 : ℝ) - h)) *
      actDeriv (Fd.W (m + 1) h) (F.βs m ^ (-(1 : ℝ) / 2)) B es Xs +
    F.lambdaSeq q Fd.a m / 2 * quadDeriv (Kseq K.params (m + 1)) B l es Xs

/-- **(e.onestep) = `Ψ` + (difference of Step 1) + (e.coefficientchange)** (09:489), derivative by
derivative, for `N ≥ 2`. -/
theorem onestep_decomp (hN : 2 ≤ N) (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (H : HaarChart N) (n : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : MeasureTheory.Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (hS : Summable fun i => dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs)
    (hW : ∀ h : Fin (q + 1), Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      dirDeriv (fun A => (Fd.W (m + 1) h).a t.2 (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))))
        B es Xs) :
    onestepDerivZ F m hm1 q Fd.a Fd.W P Z B es Xs =
      PsiDerivZ F m hm1 (Fd.W m) H n P Z B es Xs + stepOneDeriv Fd F m H n B es Xs +
        stepThreeDeriv Fd F m B es Xs := by
  rw [onestep_split hN Fd F m hm1 H n P Z B es Xs hS hW]
  unfold stepOneDeriv stepThreeDeriv
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- A field of the ball `|B| ≤ (log β_m)^D`, rescaled by `r = (β_{m+1}/β_m)^{1/2}`, lies in the ball of exponent
`expSucc K D` at the level `m + 1`. -/
theorem rescaled_ball (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) {D : ℝ} (hD : 1 ≤ D)
    {B : Field ℤ (Lie N)} (hB : ∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D) (e : Link ℤ) :
    ‖((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B) e‖ ≤ Real.log (F.βs (m + 1)) ^ expSucc K D := by
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg
    (by linarith [YMFlow.Lib.Misc.three_le_beta hm1]) (by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev])) _)]
  exact rescaled_bound F hm1 (by linarith) (norm_nonneg _) (hB e)

/-- **The termwise derivatives of `W_{m+1,h}(exp(sB))` converge** at the fields of the norm: they are terms of
`𝓡_{m+1}` at `rB` times constants. -/
theorem actTerm_summable (Fd : PertFlow K q) {u : ℝ} (hR : RemaindersOfOrder K q Fd.W u) {D : ℝ}
    (hD : 1 ≤ D) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {B : Field ℤ (Lie N)}
    (hB : ∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D) {j : ℕ} (hj : j ∈ Finset.range 3)
    (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) (h : Fin (q + 1)) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      dirDeriv (fun A => (Fd.W (m + 1) h).a t.2 (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))))
        B es Xs := by
  have h₀ : 0 < F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  have h₁ : 0 < F.βs (m + 1) := by linarith [YMFlow.Lib.Misc.three_le_beta hm1]
  obtain ⟨C', hC'⟩ := hR.2.2 (expSucc K D) (hD.trans (le_expSucc K (by linarith))) 1 one_pos
  obtain ⟨-, hsum1⟩ := (hC' F (m + 1) hm1).1 _ (rescaled_ball F hm1 hD hB)
  have hinj : Function.Injective fun t : Pt ℤ × Finset (Link ℤ) =>
      (Sum.inr (Sum.inr (h, t)) : F.RemIdx (m + 1) q) := by
    intro t t' ht
    simp only [Sum.inr.injEq, Prod.mk.injEq] at ht
    exact ht.2
  have hs := ((hsum1 j hj es Xs).comp_injective hinj).of_abs
  set r := (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2)
  have hr : r ≠ 0 := (Real.rpow_pos_of_pos (div_pos h₁ h₀) _).ne'
  have hk : -F.βs (m + 1) ^ ((1 : ℝ) - h) ≠ 0 := neg_ne_zero.2 (Real.rpow_pos_of_pos h₁ _).ne'
  refine (hs.mul_left ((-F.βs (m + 1) ^ ((1 : ℝ) - h))⁻¹ * r ^ (j + 1))).congr fun t => ?_
  have e1 := dirDeriv_comp_smul (F.remTerm (m + 1) hm1 q (Fd.W (m + 1)) (Sum.inr (Sum.inr (h, t)))) hr B es Xs
  rw [remTerm_succ_inr_inr F hm1 (Fd.W (m + 1)) h₀ h₁ (h, t), dirDeriv_const_mul] at e1
  rw [mul_assoc, ← e1, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

end YMFlow.M2.Proofs.OneStep
