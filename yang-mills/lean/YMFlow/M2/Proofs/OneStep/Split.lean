module

public import YMFlow.M2.Proofs.OneStep.Decomp
public import YMFlow.M2.Proofs.OneStep.Setup
public import YMFlow.Paper.Defs.S10

/-!
# p.onestep, (e.onestep) as `Ψ` plus the action terms

Step 3 of the proof of p.onestep (09:489-493): the function (e.onestep) is the function `Ψ` of p.comparison
with `n` polynomials (with the data `W_h = W_{m,h}`, so that `K = K_m`, `K' = K_{m+1}`, `J = J_m`), plus
`½(1 + λ_m)⟨B, K_{m+1}B⟩ + Σ_{j=1}^n β_m^{-j/2} P_j(B) - Σ_h β_{m+1}^{1-h} W_{m+1,h}(exp(β_m^{-1/2}B))`,
derivative by derivative.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The termwise derivative of `B ↦ W(exp(sB))` for a local action `W`: the sum over the terms
`a_X(θ_x exp(sB))`. -/
@[expose] noncomputable def actDeriv {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj) (s : ℝ) {l : ℕ}
    (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  ∑' t : Pt ℤ × Finset (Link ℤ), dirDeriv (fun A => W.a t.2 (translate t.1 (expField (s • A)))) B es Xs

/-- **(e.onestep) is `Ψ` plus the action terms** (09:489-493), at a coarse field `B` of `ℤ⁴` where the
termwise derivatives of `S̄_{m+1}(exp(β_m^{-1/2}B))` and of the actions `W_{m+1,h}(exp(β_m^{-1/2}B))`
converge, for `N ≥ 2` (so that `K = D²W_{m,0}(1)` is `K_m`). -/
theorem onestep_split (hN : 2 ≤ N) (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (H : HaarChart N) (n : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : MeasureTheory.Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (hS : Summable fun i => dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs)
    (hW : ∀ h : Fin (q + 1), Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      dirDeriv (fun A => (Fd.W (m + 1) h).a t.2 (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))))
        B es Xs) :
    onestepDerivZ F m hm1 q Fd.a Fd.W P Z B es Xs =
      PsiDerivZ F m hm1 (Fd.W m) H n P Z B es Xs +
        (1 + F.lambdaSeq q Fd.a m) / 2 * quadDeriv (Kseq K.params (m + 1)) B l es Xs +
        ∑ j ∈ Finset.Icc 1 n, F.βs m ^ (-(j : ℝ) / 2) *
          PjDerivZ K H q (Fd.W m 0).kernel (actionForms (Fd.W m)) j B es Xs -
        ∑ h : Fin (q + 1), F.βs (m + 1) ^ ((1 : ℝ) - h) *
          actDeriv (Fd.W (m + 1) h) (F.βs m ^ (-(1 : ℝ) / 2)) B es Xs := by
  have h₀ : 0 < F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  have h₁ : 0 < F.βs (m + 1) := by linarith [YMFlow.Lib.Misc.three_le_beta hm1]
  have hk := kernel_eq_Kseq hN Fd m
  unfold onestepDerivZ PsiDerivZ actDeriv
  rw [first_term_eq F hm1 (Fd.W (m + 1)) h₀ h₁ B es Xs hS hW, hk]
  have hp : (Kseq K.params m).prime K.params = Kseq K.params (m + 1) := rfl
  have hj : (Kseq K.params m).jmap K.params = Jseq K.params m := rfl
  rw [hp, hj]
  ring

end YMFlow.M2.Proofs.OneStep
