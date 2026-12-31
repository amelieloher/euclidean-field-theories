module

public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Misc.Misc02
public import Mathlib.Analysis.Calculus.Deriv.Star
import YMFlow.Lib.Misc.Misc04

/-!
# l.quadtransfer: words in the links

A word is a list of letters, each a link variable `U_e`, its inverse `U_e⁻¹ = U_e*`, or a constant matrix.
Its value `weval w U` is the ordered product, `wfun w U = Re tr (weval w U)`. The functions of 13:351 (the
plaquette variables in the tree gauge, `F_{p,ξ}`) are of this form. Here:
* the derivative along `t ↦ e^{t u_a at e} U` is the sum over the letters at `e` of the words with one more
  constant letter (`dW`), so the frame derivatives of every order are again sums of words;
* smoothness (`HS.IsSmooth`) of `wfun w`;
* `‖weval w U‖ ≤ ‖1‖ Π‖constants‖` (Frobenius, unitary invariance), so the bounds do not grow with the
  number of link letters.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow

variable {N : ℕ} {ι : Type}

/-- A letter of a word: a link variable (`true`) or its inverse (`false`), or a constant matrix. -/
inductive Letter (ι : Type) (N : ℕ) where
  | lnk : ι → Bool → Letter ι N
  | cst : Matrix (Fin N) (Fin N) ℂ → Letter ι N

/-- The matrix of a letter at the field `V`. -/
def Letter.val (V : ι → SU N) : Letter ι N → Matrix (Fin N) (Fin N) ℂ
  | .lnk e true => (V e : Matrix (Fin N) (Fin N) ℂ)
  | .lnk e false => star (V e : Matrix (Fin N) (Fin N) ℂ)
  | .cst M => M

/-- The value of a word, the ordered product of its letters. -/
def weval (w : List (Letter ι N)) (V : ι → SU N) : Matrix (Fin N) (Fin N) ℂ :=
  (w.map (Letter.val V)).prod

/-- `Re tr` of the value of a word. -/
def wfun (w : List (Letter ι N)) (V : ι → SU N) : ℝ := (weval w V).trace.re

theorem weval_nil (V : ι → SU N) : weval ([] : List (Letter ι N)) V = 1 := rfl

theorem weval_cons (l : Letter ι N) (w : List (Letter ι N)) (V : ι → SU N) :
    weval (l :: w) V = l.val V * weval w V := by
  simp [weval]

theorem weval_append (w w' : List (Letter ι N)) (V : ι → SU N) :
    weval (w ++ w') V = weval w V * weval w' V := by
  simp [weval, List.prod_append]

/-- The sum of the values of a list of words. -/
def wsum (ws : List (List (Letter ι N))) (V : ι → SU N) : Matrix (Fin N) (Fin N) ℂ :=
  (ws.map fun w => weval w V).sum

theorem wsum_append (ws ws' : List (List (Letter ι N))) (V : ι → SU N) :
    wsum (ws ++ ws') V = wsum ws V + wsum ws' V := by
  simp [wsum, List.sum_append]

theorem wsum_map_append (ws : List (List (Letter ι N))) (w : List (Letter ι N)) (V : ι → SU N) :
    wsum (ws.map (· ++ w)) V = wsum ws V * weval w V := by
  induction ws with
  | nil => simp [wsum]
  | cons u ws ih =>
    simp only [List.map_cons, wsum, List.sum_cons, weval_append, add_mul] at ih ⊢
    rw [ih]

theorem wsum_map_cons (ws : List (List (Letter ι N))) (l : Letter ι N) (V : ι → SU N) :
    wsum (ws.map (l :: ·)) V = l.val V * wsum ws V := by
  induction ws with
  | nil => simp [wsum]
  | cons u ws ih =>
    simp only [List.map_cons, wsum, List.sum_cons, weval_cons, mul_add] at ih ⊢
    rw [ih]

/-! ## Derivatives -/

variable [DecidableEq ι]

/-- The derivative words of one letter along `u_a` at the link `a.1`. -/
def dLet (a : HS.VecIdx ι N) : Letter ι N → List (List (Letter ι N))
  | .lnk e true => if e = a.1 then [[.cst (lieBasis N a.2).mat, .lnk e true]] else []
  | .lnk e false => if e = a.1 then [[.lnk e false, .cst (-(lieBasis N a.2).mat)]] else []
  | .cst _ => []

/-- The derivative words of a word along `u_a` at the link `a.1` (Leibniz). -/
def dW (a : HS.VecIdx ι N) : List (Letter ι N) → List (List (Letter ι N))
  | [] => []
  | l :: w => (dLet a l).map (· ++ w) ++ (dW a w).map (l :: ·)

/-- The derivative of one letter along the curve `t ↦ e^{t u_a at a.1} V`. -/
theorem hasDerivAt_letter (a : HS.VecIdx ι N) (V : ι → SU N) (l : Letter ι N) :
    HasDerivAt (fun t : ℝ => l.val (HS.expMul (t • HS.basisAt a) V)) (wsum (dLet a l) V) 0 := by
  have hc := YMFlow.Lib.Haar.hasDerivAt_cf_curve (HS.basisAt a) V
  cases l with
  | cst M => exact hasDerivAt_const (0 : ℝ) M
  | lnk e s =>
    have he : HasDerivAt (fun t : ℝ => (HS.expMul (t • HS.basisAt a) V e : Matrix (Fin N) (Fin N) ℂ))
        ((HS.basisAt a e).mat * (V e : Matrix (Fin N) (Fin N) ℂ)) 0 :=
      (hasDerivAt_pi.1 hc) e
    by_cases h : e = a.1
    · subst h
      have hb : HS.basisAt a a.1 = lieBasis N a.2 := by simp [HS.basisAt]
      rw [hb] at he
      cases s with
      | true =>
        exact he.congr_deriv (by simp [Letter.val, dLet, wsum, weval])
      | false =>
        exact he.star.congr_deriv (by simp [Letter.val, dLet, wsum, weval, star_mul, Lib.Misc.skew])
    · have hb : HS.basisAt a e = 0 := by simp [HS.basisAt, h]
      have h0 : (HS.basisAt a e).mat = 0 := by rw [hb]; rfl
      rw [h0, zero_mul] at he
      cases s with
      | true => exact he.congr_deriv (by simp [dLet, h, wsum])
      | false => exact he.star.congr_deriv (by simp [dLet, h, wsum])

/-- **The derivative of a word** along `t ↦ e^{t u_a at a.1} V`: the sum of the derivative words. -/
theorem hasDerivAt_weval (a : HS.VecIdx ι N) (V : ι → SU N) (w : List (Letter ι N)) :
    HasDerivAt (fun t : ℝ => weval w (HS.expMul (t • HS.basisAt a) V)) (wsum (dW a w) V) 0 := by
  induction w with
  | nil => exact hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin N) (Fin N) ℂ)
  | cons l w ih =>
    have h := (hasDerivAt_letter a V l).fun_mul ih
    simp only [weval_cons]
    have e0 : HS.expMul ((0 : ℝ) • HS.basisAt a) V = V := by
      funext e
      simp [HS.expMul, YMFlow.Lib.SUChart.expSU_zero']
    rw [e0] at h
    refine h.congr_deriv ?_
    show _ = wsum ((dLet a l).map (· ++ w) ++ (dW a w).map (l :: ·)) V
    rw [wsum_append, wsum_map_append, wsum_map_cons]

/-! ## Real parts of traces -/

/-- `M ↦ Re tr M` as a continuous real linear map. -/
def reTrL (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Complex.reLm.comp ((Matrix.traceLinearMap (Fin N) ℂ ℂ).restrictScalars ℝ))

omit [DecidableEq ι] in
theorem wfun_eq (w : List (Letter ι N)) (V : ι → SU N) : wfun w V = reTrL N (weval w V) := rfl

/-- The sum of `wfun` over a list of words. -/
def wsumR (ws : List (List (Letter ι N))) (V : ι → SU N) : ℝ := (ws.map fun w => wfun w V).sum

omit [DecidableEq ι] in
theorem reTrL_wsum (ws : List (List (Letter ι N))) (V : ι → SU N) :
    reTrL N (wsum ws V) = wsumR ws V := by
  induction ws with
  | nil => simp [wsum, wsumR]
  | cons u ws ih =>
    simp only [wsum, wsumR, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih]
    rfl

/-- The derivative of `Re tr` of a word along `t ↦ e^{t u_a at a.1} V`. -/
theorem hasDerivAt_wfun (a : HS.VecIdx ι N) (V : ι → SU N) (w : List (Letter ι N)) :
    HasDerivAt (fun t : ℝ => wfun w (HS.expMul (t • HS.basisAt a) V)) (wsumR (dW a w) V) 0 := by
  exact ((reTrL N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_weval a V w)).congr_deriv
    (reTrL_wsum _ _)

/-! ## Smoothness -/

omit [DecidableEq ι] in
theorem contDiff_letter [Fintype ι] (V : ι → SU N) (l : Letter ι N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ι → Lie N => l.val (HS.expMul x V)) := by
  cases l with
  | cst M => exact contDiff_const
  | lnk e s =>
    have h : ContDiff ℝ n (fun x : ι → Lie N => (HS.expMul x V e : Matrix (Fin N) (Fin N) ℂ)) :=
      (contDiff_apply ℝ (Matrix (Fin N) (Fin N) ℂ) e).comp (YMFlow.Lib.Haar.contDiff_cf_expMul V)
    cases s with
    | true => exact h
    | false => exact (starL' ℝ : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ).contDiff.comp h

omit [DecidableEq ι] in
theorem contDiff_weval [Fintype ι] (V : ι → SU N) (w : List (Letter ι N)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ι → Lie N => weval w (HS.expMul x V)) := by
  induction w with
  | nil => exact contDiff_const
  | cons l w ih =>
    simp only [weval_cons]
    exact (contDiff_letter V l).mul ih

omit [DecidableEq ι] in
theorem isSmooth_wfun [Fintype ι] (w : List (Letter ι N)) : HS.IsSmooth (wfun w) := fun V =>
  ((reTrL N).contDiff.comp (contDiff_weval V w)).contDiffAt

/-! ## Bounds -/

/-- The product of the norms of the constant letters. -/
def cnorm : List (Letter ι N) → ℝ
  | [] => 1
  | .lnk _ _ :: w => cnorm w
  | .cst M :: w => ‖M‖ * cnorm w

/-- The number of link letters. -/
def nlk : List (Letter ι N) → ℕ
  | [] => 0
  | .lnk _ _ :: w => nlk w + 1
  | .cst _ :: w => nlk w

omit [DecidableEq ι] in
theorem cnorm_nonneg (w : List (Letter ι N)) : 0 ≤ cnorm w := by
  induction w with
  | nil => simp [cnorm]
  | cons l w ih => cases l with
    | lnk e s => simpa [cnorm] using ih
    | cst M => simpa [cnorm] using mul_nonneg (norm_nonneg M) ih

omit [DecidableEq ι] in
theorem cnorm_append (w w' : List (Letter ι N)) : cnorm (w ++ w') = cnorm w * cnorm w' := by
  induction w with
  | nil => simp [cnorm]
  | cons l w ih => cases l with
    | lnk e s => simpa [cnorm] using ih
    | cst M => simp [cnorm, ih, mul_assoc]

omit [DecidableEq ι] in
theorem nlk_append (w w' : List (Letter ι N)) : nlk (w ++ w') = nlk w + nlk w' := by
  induction w with
  | nil => simp [nlk]
  | cons l w ih => cases l with
    | lnk e s => simp [nlk, ih]; omega
    | cst M => simpa [nlk] using ih

omit [DecidableEq ι] in
/-- **Unitary invariance**: the value of a word is bounded by `‖1‖` times the product of the norms of its
constant letters. -/
theorem norm_weval_le (w : List (Letter ι N)) (V : ι → SU N) :
    ‖weval w V‖ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ * cnorm w := by
  induction w with
  | nil => simp [weval_nil, cnorm]
  | cons l w ih =>
    rw [weval_cons]
    cases l with
    | lnk e s =>
      cases s with
      | true =>
        have hU : star (V e : Matrix (Fin N) (Fin N) ℂ) * (V e : Matrix (Fin N) (Fin N) ℂ) = 1 :=
          Unitary.star_mul_self_of_mem (YMFlow.Lib.SUChart.mem_unitary (V e))
        rw [Letter.val, YMFlow.Lib.Misc.frob_mul_unitary_left hU]
        simpa [cnorm] using ih
      | false =>
        have hU : star (star (V e : Matrix (Fin N) (Fin N) ℂ)) * star (V e : Matrix (Fin N) (Fin N) ℂ) = 1 := by
          rw [star_star]; exact YMFlow.Lib.SUChart.self_mul_star_SU (V e)
        rw [Letter.val, YMFlow.Lib.Misc.frob_mul_unitary_left hU]
        simpa [cnorm] using ih
    | cst M =>
      calc ‖M * weval w V‖ ≤ ‖M‖ * ‖weval w V‖ := norm_mul_le _ _
        _ ≤ ‖M‖ * (‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ * cnorm w) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ * cnorm (Letter.cst M :: w) := by simp [cnorm]; ring

omit [DecidableEq ι] in
theorem exists_reTr_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ M : Matrix (Fin N) (Fin N) ℂ, |reTrL N M| ≤ C * ‖M‖ := by
  obtain ⟨C, hC, h⟩ := SemilinearMapClass.bound_of_continuous (reTrL N) (reTrL N).continuous
  exact ⟨C, hC, fun M => by simpa [Real.norm_eq_abs] using h M⟩

/-- The constant of `|Re tr M| ≤ cTr N ‖M‖`. -/
def cTr (N : ℕ) : ℝ := Classical.choose (exists_reTr_bound N)

theorem cTr_pos (N : ℕ) : 0 < cTr N := (Classical.choose_spec (exists_reTr_bound N)).1

theorem abs_reTrL_le (M : Matrix (Fin N) (Fin N) ℂ) : |reTrL N M| ≤ cTr N * ‖M‖ :=
  (Classical.choose_spec (exists_reTr_bound N)).2 M

/-- The constant `K₀ = cTr N ‖1‖` of the bound of a word. -/
def cK0 (N : ℕ) : ℝ := cTr N * ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖

theorem cK0_nonneg (N : ℕ) : 0 ≤ cK0 N := mul_nonneg (cTr_pos N).le (norm_nonneg _)

omit [DecidableEq ι] in
theorem abs_wfun_le (w : List (Letter ι N)) (V : ι → SU N) : |wfun w V| ≤ cK0 N * cnorm w := by
  rw [wfun_eq]
  calc |reTrL N (weval w V)| ≤ cTr N * ‖weval w V‖ := abs_reTrL_le _
    _ ≤ cTr N * (‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ * cnorm w) :=
      mul_le_mul_of_nonneg_left (norm_weval_le w V) (cTr_pos N).le
    _ = cK0 N * cnorm w := by rw [cK0]; ring

/-- Every derivative word has one more constant letter, of norm `‖u_a‖`, and the same link letters. -/
theorem dW_spec (a : HS.VecIdx ι N) (w : List (Letter ι N)) :
    ∀ w' ∈ dW a w, cnorm w' = ‖(lieBasis N a.2).mat‖ * cnorm w ∧ nlk w' = nlk w := by
  induction w with
  | nil => simp [dW]
  | cons l w ih =>
    intro w' hw'
    simp only [dW, List.mem_append, List.mem_map] at hw'
    rcases hw' with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · cases l with
      | cst M => simp [dLet] at hu
      | lnk e s =>
        cases s <;> by_cases h : e = a.1 <;> simp [dLet, h] at hu <;> subst hu <;>
          simp [cnorm, nlk, norm_neg]
    · obtain ⟨h1, h2⟩ := ih u hu
      cases l with
      | lnk e s => exact ⟨by simpa [cnorm] using h1, by simp [nlk, h2]⟩
      | cst M => exact ⟨by simp [cnorm, h1]; ring, by simpa [nlk] using h2⟩

end YMFlow.M456.Proofs.QuadTransfer
