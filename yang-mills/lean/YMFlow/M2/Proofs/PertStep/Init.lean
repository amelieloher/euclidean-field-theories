module

public import YMFlow.M2.Proofs.PertStep.Unique
public import YMFlow.M2.Proofs.PertStep.Wilson
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.OneStep.OneStep07
import YMFlow.Lib.OneStep.OneStep10
import YMFlow.Lib.Torus.Torus13

/-!
# x.pertstep, helper: the initial level (`PartInit`)

(a) Wilson's action (the canonical family `canonicalWilsonTerm` of M1, as a local action, `exists_wilsonLA`)
and zero, with the rate `1`: `D²W_0(1) = curlKern ⊗ ⟨,⟩ = K_0 ⊗ ⟨,⟩`, `π(K_0) = 1` (l.km at `m = 0`),
`π(0) = 0`, and the bounds of `SecondDerivBounds` hold with `C = 1` (`curlKern.quad = curlSq`, symbol
`K̂_0`). (b) x.jetform with `q = 0`, `a = 0` and the single action `W`: `D^lW(1)` (`l ≥ 2`) is the coefficient
form `finCoeff` of a function which reads `W` only through `W(exp(sB)) - W(1)` at finitely supported `B`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- `D^lW(1)`, `l ≥ 2`, as a coefficient form of the reproduced expansion with `q = 0`, `a = 0`. -/
theorem coverForm_eq_finCoeff (hJ : JetForm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj)
    (l : ℕ) (hl : 2 ≤ l) (hl1 : 1 ≤ l) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    coverForm W.a l hl1 es Xs = finCoeff (reproducedCoeff (0 : ℕ → ℝ) ![W] (l - 2)) l es Xs := by
  rw [hJ.1 0 c Cj 0 ![W] (l - 2) l es Xs]
  unfold jetComb
  rw [if_pos (by omega)]
  have e : (l - 2 + 2 - l) / 2 = 0 := by omega
  rw [e, Finset.sum_range_one, Nat.sub_zero, hJ.2.2.1 0 0 0, one_smul]
  unfold actionForms
  rw [dif_pos hl1, dif_pos (by omega)]
  rfl

theorem reproducedCoeff_congr {c c' : ℝ} {Cj Cj' : ℕ → ℝ} (W : LocalAction N c Cj)
    (W' : LocalAction N c' Cj') (hdiff : ∀ U V : Field ℤ (SU N), FinDiff U V → W.diff U V = W'.diff U V)
    (j : ℕ) : reproducedCoeff (0 : ℕ → ℝ) ![W] j = reproducedCoeff (0 : ℕ → ℝ) ![W'] j := by
  have key : ∀ (B : Link ℤ →₀ Lie N) (s : ℝ), W.diff 1 (expField (s • (B : Link ℤ → Lie N))) =
      W'.diff 1 (expField (s • (B : Link ℤ → Lie N))) := fun B s => hdiff _ _ (Lib.Misc.finDiff_exp B s)
  funext B
  unfold reproducedCoeff
  refine Finset.sum_congr rfl fun h _ => ?_
  have h0 : h = 0 := Fin.ext (by have := h.isLt; omega)
  subst h0
  simp only [Matrix.cons_val_zero, key]

/-- Part (b) of `PartInit`. -/
theorem partInitB (hJ : JetForm.Stmt N) (hD : DerivNorm.Stmt N) {c c' : ℝ} {Cj Cj' : ℕ → ℝ}
    (W : LocalAction N c Cj) (W' : LocalAction N c' Cj')
    (hdiff : ∀ U V : Field ℤ (SU N), FinDiff U V → W.diff U V = W'.diff U V) (l : ℕ) (hl : 1 ≤ l) :
    coverForm W.a l hl = coverForm W'.a l hl := by
  by_cases l1 : l = 1
  · subst l1
    rw [Lib.OneStep.coverForm_one hD W.toLocalTerms, Lib.OneStep.coverForm_one hD W'.toLocalTerms]
  · funext es
    ext Xs
    rw [coverForm_eq_finCoeff hJ W l (by omega) hl, coverForm_eq_finCoeff hJ W' l (by omega) hl,
      reproducedCoeff_congr W W' hdiff]

/-- The bounds of `SecondDerivBounds` for local terms with the kernel `curl* curl` and the rate `1`. -/
theorem secondDerivBounds_curl {Cj : ℕ → ℝ} (W : LocalTerms N 1 Cj) (hW : W.kernel = curlKern) :
    SecondDerivBounds W 1 := by
  refine ⟨fun A => ?_, fun k => ?_⟩
  · rw [hW, curlKern_quad]
    exact ⟨by rw [one_mul], by rw [one_mul]⟩
  · have e : W.symbol k - symbolK0 k = 0 := by
      ext i i'
      rw [LocalTerms.symbol_eq_symbolK, hW, Matrix.sub_apply, Lib.Torus.symbolK_curl_eq, sub_self]
      rfl
    rw [e]
    have : mnorm (0 : Matrix Dir Dir ℂ) = 0 := by simp [mnorm]
    rw [this]
    positivity

/-- Part (a) of `PartInit`. -/
theorem partInitA {K : Construction N ε} (hKm : KmAll.Stmt N ε K) (q : ℕ) :
    ∃ (c : ℝ) (Cj : ℕ → ℝ) (W : Fin (q + 1) → LocalAction N c Cj),
      (∀ U V : Field ℤ (SU N), FinDiff U V → (W 0).diff U V = wilsonDiff U V) ∧
      (∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → ∀ U V : Field ℤ (SU N), FinDiff U V → (W h).diff U V = 0) ∧
      PertLevel K q 0 W := by
  obtain ⟨Bj, W0, hWa, hWd⟩ := exists_wilsonLA K.two_le_N 1 one_pos
  obtain ⟨cK, νK, CK, -, -, -, -, hbody, -⟩ := hKm.2.2
  have hk : W0.kernel = curlKern := Lib.OneStep.kernel_canon K.two_le_N W0.toLocalTerms hWa
  let W : Fin (q + 1) → LocalAction N 1 Bj := fun h => if (h : ℕ) = 0 then W0 else zeroLA Bj one_pos
  have hW0 : W 0 = W0 := if_pos rfl
  have hWh : ∀ h : Fin (q + 1), (h : ℕ) ≠ 0 → W h = zeroLA Bj one_pos := fun h hh => if_neg hh
  refine ⟨1, Bj, W, fun U V _ => ?_, fun h hh U V _ => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW0]
    exact hWd U V
  · rw [hWh h hh]
    exact zeroLA_diff Bj one_pos U V
  · intro e e' X Y
    rw [hW0]
    exact Lib.OneStep.hessian_canon W0.toLocalTerms hWa e e' X Y
  · rw [hW0]
    show W0.kernel.HasMaxwell 1
    rw [hk]
    exact (hbody 0 0).1.2.2.2.2.2.2.1
  · intro h hh
    rw [hWh h hh]
    show (zeroLA (N := N) Bj one_pos).kernel.HasMaxwell 0
    rw [zeroLA_kernel]
    exact Lib.Laplace.hasMaxwell_zero
  · refine ⟨1, ?_⟩
    rw [hW0]
    exact secondDerivBounds_curl W0.toLocalTerms hk

/-- **The initial level** (`PartInit`). -/
theorem partInit {K : Construction N ε} (hKm : KmAll.Stmt N ε K) (hJ : JetForm.Stmt N)
    (hD : DerivNorm.Stmt N) : _root_.YMFlow.M2.PertStep.PartInit N ε K :=
  ⟨partInitA hKm, fun _ _ _ _ W W' hdiff l hl => partInitB hJ hD W W' hdiff l hl⟩

end YMFlow.M2.Proofs.PertStep
