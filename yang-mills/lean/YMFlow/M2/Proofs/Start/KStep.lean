module

public import YMFlow.M2.Proofs.Start.Wt
public import YMFlow.M2.Proofs.Start.Hess0
public import YMFlow.M2.Proofs.Start.Norm
public import YMFlow.Lib.Taylor.Taylor38
public import YMFlow.Lib.Series.Series07

/-!
# l.start, Step 1: (e.ktilde) from p.comparison and l.gaussaverage

The data `q = 0`, `W_0 = W̃_m` (`wtData`), `u = 1`, `n = 0` (09:424). At `B = 0` the second derivative of the
function (e.comparison) at `(e, e')` in the direction `t_a` at both links is
`(β_{m+1}/β_m) K̃_{m+1}(e,e') + E''(e,e') - K̃_m'(e,e') - E[D²𝓡(Z)](e,e')` (the terms of `β_{m+1}W̃_{m+1}` give
`β_{m+1} β_m^{-1} K̃_{m+1}`, Lib `tsum_wterm`; `½ quadDeriv` gives `K̃_m'` by symmetry), so the weighted row sums
of `(β_{m+1}/β_m) K̃_{m+1} - K̃_m'` are at most `‖Ψ‖_4 + ‖E[𝓡(J·+Z)]‖_4` plus those of the second derivative
`E''` of the `E`-terms of `S̄_{m+1}` (a hypothesis here), and `|β_{m+1}/β_m - 1| ≤ 2κ log b / β_m`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem cons_two (e : Link ℤ) (fs : Fin 1 → Link ℤ) :
    (Fin.cons e fs : Fin 2 → Link ℤ) = ![e, fs 0] := by
  funext i; fin_cases i <;> rfl

theorem tupleDiam_cons_one (e : Link ℤ) (fs : Fin 1 → Link ℤ) :
    tupleDiam (Fin.cons e fs : Fin 2 → Link ℤ) = ldist e (fs 0) := by
  rw [cons_two]
  exact le_antisymm (YMFlow.Lib.OneStep.tupleDiam_two _) (YMFlow.Lib.Misc.ldist_le_tupleDiam e (fs 0))

/-- The sum of the norm (e.norm) at the order two, the field `0` and the first link `e`. -/
theorem le_normDOf_one {f : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞} {β D : ℝ}
    (hβ : 1 ≤ β) (e : Link ℤ) :
    ∑' fs : Fin 1 → Link ℤ, ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
      f 2 0 (Fin.cons e fs) ≤ normDOf f β D := by
  have hA : ∀ e' : Link ℤ, ‖(0 : Field ℤ (Lie N)) e'‖ ≤ Real.log β ^ D := fun _ => by
    rw [Pi.zero_apply, norm_zero]; exact Real.rpow_nonneg (Real.log_nonneg hβ) D
  unfold normDOf
  exact le_iSup₂_of_le 1 (by simp) (le_iSup₂_of_le (0 : Field ℤ (Lie N)) hA (le_iSup_of_le e le_rfl))

/-- The terms `β_{m'} a'_Y ∘ θ_x` of `S̄_{m'}(exp(sA))` at `A = 0`: their second derivatives sum to
`β_{m'} s² K̃_{m'}(e,e') ⟨X, X⟩`. -/
theorem sbar_inl_zero (hNo : Normal.Stmt N ε K) (F : Flow K) {m' : ℕ} (hm' : F.Def m') (s : ℝ)
    (e : Link ℤ) (fs : Fin 1 → Link ℤ) (X : Lie N) :
    ∑' t : Pt ℤ × Finset (Link ℤ), dirDeriv (F.sbarTerm m' hm' s (Sum.inl t)) 0
        (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => X) =
      F.βs m' * s ^ 2 * F.Kt m' hm' e (fs 0) * inner ℝ X X := by
  have hX : (fun _ : Fin 2 => X) = ![X, X] := by funext i; fin_cases i <;> rfl
  have h1 : ∀ t : Pt ℤ × Finset (Link ℤ), dirDeriv (F.sbarTerm m' hm' s (Sum.inl t)) 0
      (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => X) =
      dirDeriv (fun A => F.βs m' * (nD hNo F m' hm').W.a t.2 (translate t.1 (expField A))) 0
        ![e, fs 0] ![s • X, s • X] := by
    intro t
    rw [cons_two, hX, nD_a]
    have h2 := dirDeriv_comp_smul (fun A => F.βs m' * F.Wterm m' hm' t.2 (translate t.1 (expField A))) s
      ![e, fs 0] ![X, X]
    have h3 : (fun i => s • (![X, X] : Fin 2 → Lie N) i) = ![s • X, s • X] := by
      funext i; fin_cases i <;> rfl
    rw [h3] at h2
    exact h2
  simp only [h1]
  rw [YMFlow.Lib.Taylor.tsum_wterm, ← nD_kernel, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `PsiDerivZ` at `B = 0` and the order two, for `n = 0` and a symmetric `K'`. -/
theorem psi_zero_eq {c : ℝ} {Cj : ℕ → ℝ} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (W : Fin (0 + 1) → LocalAction N c Cj) (H : HaarChart N) {Ω₀ : Type} [MeasurableSpace Ω₀]
    (P : MeasureTheory.Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) (e : Link ℤ) (fs : Fin 1 → Link ℤ)
    (X : Lie N) (hsym : ((W 0).kernel.prime K.params).IsSymm) :
    PsiDerivZ F m hm1 W H 0 P Z (0 : Field ℤ (Lie N)) (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => X) =
      (∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) 0
          (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => X)) -
        (W 0).kernel.prime K.params e (fs 0) * inner ℝ X X -
        ∑' p : F.RemIdx m 0 × (Fin 2 → Link ℤ),
          remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) 0 (Fin.cons e fs : Fin 2 → Link ℤ)
            (fun _ => X) p.1 p.2 := by
  unfold PsiDerivZ
  have hq : quadDeriv ((W 0).kernel.prime K.params) (0 : Field ℤ (Lie N)) 2
      (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => X) =
      2 * ((W 0).kernel.prime K.params e (fs 0) * inner ℝ X X) := by
    show (((W 0).kernel.prime K.params) e (fs 0) + ((W 0).kernel.prime K.params) (fs 0) e) *
      inner ℝ X X = _
    rw [hsym (fs 0) e]; ring
  rw [hq, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
  ring

end YMFlow.M2.Proofs.Start
