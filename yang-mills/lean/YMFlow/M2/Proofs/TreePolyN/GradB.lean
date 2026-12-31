module

public import YMFlow.M2.Proofs.TreePolyN.GradA
public import YMFlow.M2.Proofs.TreePolyN.Norm
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.LatticeSym.LatticeSym04
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Poly.PJ2
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor23
import YMFlow.Lib.LatticeSym.XU1

/-!
# TreePolyN: `(P∘𝒲)_0 = P` if `P` vanishes on gradients (12:87)

`𝒲_0(A) = A + ∇(-φ_A)` with `φ_A` of linear growth, so M1 `GradInv` (Statement 4.3) gives
`P(𝒲_0 A) = P(A)` for the M1 polynomial with the forms of `P`; the Taylor kernels of `A ↦ P(A)` are
the (symmetric) kernels of `P`.

The bounds `Lib.LatticeSym.norm_phiA` and `Lib.LatticeSym.W0_eq_add_grad` are the library's (`Lib.LatticeSym.XU1`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset

variable {N : ℕ}

/-! ## The M1 polynomial with the forms of `P` -/

/-! ## `(P∘𝒲)_0 = P` -/

private theorem norm_lsum_le (A : Field ℤ (Lie N)) :
    ∀ L : List (Link ℤ × Bool),
      ‖(L.map fun a => Lib.OneStep.sgn a.2 • A a.1).sum‖ ≤ (L.map fun a => ‖A a.1‖).sum
  | [] => by simp
  | a :: L => by
    simp only [List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_lsum_le A L))
    rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]

theorem compW_zero_eval (hGI : GradInv.Stmt N) {ν : ℝ} (hν : 0 < ν) {P : ZPoly N} {d : ℕ}
    (hd : P.DegLE d) (hS : P.IsSymm) (hP : ZPoly.wnorm ν P ≠ ⊤) (hG : Growth P)
    (hV : ∀ l, (CKern.toForm (P l)).VanishesOnGrad) (A : Field ℤ (Lie N))
    (hA : {e | A e ≠ 0}.Finite) : compW P 0 A = ZPoly.eval P A := by
  classical
  rw [compW_zero_eq]
  set T := hA.toFinset
  set M := ∑ f ∈ T, ‖A f‖ with hMd
  have hAM : ∀ e, ‖A e‖ ≤ M := fun e => by
    by_cases he : e ∈ T
    · exact Finset.single_le_sum (f := fun f => ‖A f‖) (fun _ _ => norm_nonneg _) he
    · have : A e = 0 := by
        by_contra h
        exact he (hA.mem_toFinset.2 h)
      rw [this, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hWM : ∀ e, ‖W0 A e‖ ≤ 3 * M := fun e => by
    obtain ⟨z, i⟩ := e
    rw [Lib.OneStep.W0_eq_loop]
    refine (norm_lsum_le A _).trans (sum_loopL_le z i (fun f => ‖A f‖) (fun _ => norm_nonneg _) T
      fun f hf => ?_)
    have : A f = 0 := by
      by_contra h
      exact hf (hA.mem_toFinset.2 h)
    simp [this]
  have hQ : (Lib.Taylor.toPoly P hd hS).wnorm ν ≠ ⊤ := ne_top_of_le_ne_top hP (Lib.Taylor.wnorm_toPoly P hd hS ν)
  have hg : GrowsPoly A := ⟨M, 0, fun e => by simpa using hAM e⟩
  have hgp : GrowsPolyPt (fun x => -phiA A x) := ⟨4 * M, 1, fun x => by
    rw [norm_neg]
    refine (Lib.LatticeSym.norm_phiA A M hAM x).trans ?_
    have : (0 : ℝ) ≤ pdist x 0 := Nat.cast_nonneg _
    have hM : 0 ≤ M := (norm_nonneg _).trans (hAM (0, 0))
    nlinarith⟩
  have h := ((hGI d ν hν (Lib.Taylor.toPoly P hd hS) hQ A hg).2 hV _ hgp).2
  rw [← Lib.LatticeSym.W0_eq_add_grad] at h
  rw [← Lib.Taylor.eval_toPoly P hd hS hG.summable (W0 A) _ hWM, ← Lib.Taylor.eval_toPoly P hd hS hG.summable A _ hAM]
  exact h

/-- **(i), gradients**: if `P` vanishes on gradients then `(P∘𝒲)_0 = P`. -/
theorem compWPoly_zero_self (hGI : GradInv.Stmt N) {ν : ℝ} (hν : 0 < ν) {P : ZPoly N} {d : ℕ}
    (hd : P.DegLE d) (hS : P.IsSymm) (hP : ZPoly.wnorm ν P ≠ ⊤) (hG : Growth P)
    (hV : ∀ l, (CKern.toForm (P l)).VanishesOnGrad) : compWPoly P 0 = P := by
  funext l z
  have hfun : (fun t : Fin l → ℝ => compW P 0 (∑ i, t i • Pi.single (z i).1 (lieBasis N (z i).2))) =
      fun t => ZPoly.eval P (∑ i, t i • Pi.single (z i).1 (lieBasis N (z i).2)) := by
    funext t
    exact compW_zero_eval hGI hν hd hS hP hG hV _ (Lib.Poly.single_sum_finite t z)
  change taylorKernelZ (compW P 0) l z = P l z
  unfold taylorKernelZ
  rw [hfun]
  change taylorKernelZ (ZPoly.eval P) l z = P l z
  rw [Lib.Taylor.tk_kernel (Lib.Taylor.eval_polyRep hd)]
  split_ifs with hl
  · rw [Finset.sum_congr rfl fun σ _ => hS l z σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast l.factorial_ne_zero), one_mul]
  · rw [hd l (by omega)]
    rfl

end YMFlow.M2.Proofs.TreePolyN
