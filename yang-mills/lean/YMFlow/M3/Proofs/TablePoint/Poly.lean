module

public import YMFlow.M3.Table.Cert
public import YMFlow.M3.Proofs.TablePoint.Unf
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# x.table.point, helper: evaluation of the sparse polynomials of `M3/Table/Comp`

A monomial number `m = ∏ p_v^{e_v}` is evaluated by `∏_{v<9} env_v^{e_v}` (`0` at `m = 0`), which is multiplicative
(`Nat.factorization_mul`); a polynomial by the sum of its terms. The operations of Comp (`insT`, `ins`, `padd`, `psmul`,
`pmul`, …) are evaluated by `+`, scalar multiplication and `*`. With `wSplit` (`m = 11^k·m'`), `checkDiff d = true`
gives `peval d = 0` wherever `w|x|² = 1`; with `check_true`, `peval integrand = peval target`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow.M3.Table

/-- The value of a monomial number. -/
def monoEval (env : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ∏ v ∈ Finset.range 9, env v ^ (m.factorization (unitM v))

/-- The value of a polynomial. -/
def peval (env : ℕ → ℝ) (p : Poly) : ℝ := (p.map fun t => (t.2 : ℝ) * monoEval env t.1).sum

variable (env : ℕ → ℝ)

theorem monoEval_mul (m m' : ℕ) : monoEval env (m * m') = monoEval env m * monoEval env m' := by
  by_cases hm : m = 0
  · simp [monoEval, hm]
  by_cases hm' : m' = 0
  · simp [monoEval, hm']
  simp only [monoEval, mul_eq_zero, hm, hm', or_self, if_false, Nat.factorization_mul hm hm', Finsupp.add_apply,
    pow_add, Finset.prod_mul_distrib]

theorem monoEval_one : monoEval env 1 = 1 := by simp [monoEval]

theorem monoEval_pow (m k : ℕ) : monoEval env (m ^ k) = monoEval env m ^ k := by
  induction k with
  | zero => simp [monoEval_one]
  | succ k ih => rw [pow_succ, monoEval_mul, ih, pow_succ]

theorem monoEval_unitM (v : ℕ) (hv : v < 9) : monoEval env (unitM v) = env v := by
  have hp : ∀ v, (unitM v).Prime := fun v => by
    match v with
    | 0 => exact (by norm_num : Nat.Prime 2)
    | 1 => exact (by norm_num : Nat.Prime 3)
    | 2 => exact (by norm_num : Nat.Prime 5)
    | 3 => exact (by norm_num : Nat.Prime 7)
    | 4 => exact (by norm_num : Nat.Prime 11)
    | 5 => exact (by norm_num : Nat.Prime 13)
    | 6 => exact (by norm_num : Nat.Prime 17)
    | 7 => exact (by norm_num : Nat.Prime 19)
    | v + 8 => exact (by norm_num : Nat.Prime 23)
  have h0 : unitM v ≠ 0 := (hp v).ne_zero
  simp only [monoEval, h0, if_false, Nat.Prime.factorization (hp v), Finsupp.single_apply]
  interval_cases v <;> simp [Finset.prod_range_succ, ud_unitM_0, ud_unitM_1, ud_unitM_2, ud_unitM_3, ud_unitM_4, ud_unitM_5,
    ud_unitM_6, ud_unitM_7, ud_unitM_8]

@[simp] theorem peval_nil : peval env [] = 0 := by simp [peval]

@[simp] theorem peval_cons (t : ℕ × ℚ) (p : Poly) :
    peval env (t :: p) = (t.2 : ℝ) * monoEval env t.1 + peval env p := by
  simp [peval]

theorem monoCmp_eq {m m' : ℕ} (h : monoCmp m m' = .eq) : m = m' := by
  unfold monoCmp at h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · simp [hl] at h
  · simp [hl, Nat.not_lt.mpr hl.le] at h

theorem peval_insT (m : ℕ) (c : ℚ) (p : Poly) :
    peval env (insT m c p) = (c : ℝ) * monoEval env m + peval env p := by
  induction p with
  | nil => simp [ud_insT_nil]
  | cons t p ih =>
    obtain ⟨m', c'⟩ := t
    simp only [ud_insT_cons]
    split
    · simp
    · rename_i h
      have hm := monoCmp_eq h
      subst hm
      split_ifs with hc
      · have hc' : (c : ℝ) + c' = 0 := by exact_mod_cast (beq_iff_eq.mp hc)
        simp only [peval_cons]
        linear_combination (-(monoEval env m)) * hc'
      · simp only [peval_cons]
        push_cast
        ring
    · simp only [peval_cons, ih]
      ring

theorem peval_ins (m : ℕ) (c : ℚ) (p : Poly) :
    peval env (ins m c p) = (c : ℝ) * monoEval env m + peval env p := by
  unfold ins
  split_ifs with hc
  · rw [beq_iff_eq.mp hc]
    simp
  · exact peval_insT env m c p

theorem peval_padd (p q : Poly) : peval env (padd p q) = peval env p + peval env q := by
  unfold padd
  induction q generalizing p with
  | nil => simp
  | cons t q ih =>
    rw [List.foldl_cons, ih, peval_ins, peval_cons]
    ring

theorem peval_psmul (c : ℚ) (p : Poly) : peval env (psmul c p) = (c : ℝ) * peval env p := by
  unfold psmul
  split_ifs with hc
  · rw [beq_iff_eq.mp hc]
    simp
  · induction p with
    | nil => simp
    | cons t p ih =>
      simp only [List.map_cons, peval_cons] at ih ⊢
      rw [ih]
      push_cast
      ring

theorem peval_pneg (p : Poly) : peval env (pneg p) = -peval env p := by
  rw [ud_pneg, peval_psmul]
  push_cast
  ring

private theorem peval_inner (m : ℕ) (c : ℚ) (q acc : Poly) :
    peval env (q.foldl (fun acc' t' => ins (monoMul m t'.1) (c * t'.2) acc') acc) =
      peval env acc + (c : ℝ) * monoEval env m * peval env q := by
  induction q generalizing acc with
  | nil => simp
  | cons t q ih =>
    rw [List.foldl_cons, ih, peval_ins, ud_monoMul, monoEval_mul, peval_cons]
    push_cast
    ring

theorem peval_pmul (p q : Poly) : peval env (pmul p q) = peval env p * peval env q := by
  unfold pmul
  have key : ∀ acc : Poly, peval env (p.foldl (fun acc t => q.foldl
      (fun acc' t' => ins (monoMul t.1 t'.1) (t.2 * t'.2) acc') acc) acc) = peval env acc + peval env p * peval env q := by
    induction p with
    | nil => simp
    | cons t p ih =>
      intro acc
      rw [List.foldl_cons, ih, peval_inner, peval_cons]
      ring
  rw [key]
  simp

theorem peval_pconst (c : ℚ) : peval env (pconst c) = c := by
  unfold pconst
  split_ifs with hc
  · rw [beq_iff_eq.mp hc]
    simp
  · simp [ud_zeroM, monoEval_one]

theorem peval_pvar (v : ℕ) (hv : v < 9) : peval env (pvar v) = env v := by
  simp [ud_pvar, monoEval_unitM env v hv]

/-- A fold of additions. -/
theorem peval_foldl_padd {α : Type} (g : α → Poly) (l : List α) (acc : Poly) :
    peval env (l.foldl (fun acc t => padd acc (g t)) acc) = peval env acc + (l.map fun t => peval env (g t)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, ih, peval_padd, List.map_cons, List.sum_cons]
    ring

/-- The nested folds over `idx4` are sums over `Fin 4`. -/
theorem peval_foldl_idx4 (F : Poly → ℕ → Poly) (h : ℕ → ℝ) (hF : ∀ acc i, peval env (F acc i) = peval env acc + h i)
    (acc : Poly) : peval env (idx4.foldl F acc) = peval env acc + ∑ i : Fin 4, h i := by
  simp only [ud_idx4, List.foldl_cons, List.foldl_nil, hF, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-! ## The check -/

theorem wSplit_spec (f m : ℕ) : m = 11 ^ (wSplit f m).1 * (wSplit f m).2 := by
  induction f generalizing m with
  | zero => simp [ud_wSplit_zero]
  | succ f ih =>
    simp only [ud_wSplit_succ]
    split_ifs with h
    · have h11 : m % 11 = 0 := beq_iff_eq.mp h
      have := ih (m / 11)
      simp only
      rw [pow_succ, mul_assoc, mul_comm 11, ← mul_assoc, ← this]
      omega
    · simp

theorem monoEval_wSplit (m : ℕ) :
    monoEval env m = env 4 ^ wPow m * monoEval env (dropW m) := by
  conv_lhs => rw [wSplit_spec 16 m]
  rw [monoEval_mul, monoEval_pow, show (11 : ℕ) = unitM 4 from rfl, monoEval_unitM env 4 (by norm_num)]
  rfl

theorem peval_ppow (p : Poly) (n : ℕ) : peval env (ppow p n) = peval env p ^ n := by
  induction n with
  | zero => simp [ud_ppow_zero, peval_pconst]
  | succ n ih => rw [ud_ppow_succ, peval_pmul, ih, pow_succ, mul_comm]

/-- `|x|²` from the environment. -/
def r2E : ℝ := env 0 ^ 2 + env 1 ^ 2 + env 2 ^ 2 + env 3 ^ 2

theorem peval_xP (a : ℕ) (ha : a < 4) : peval env (xP a) = env a := peval_pvar env a (by omega)

theorem peval_r2P : peval env r2P = r2E env := by
  simp only [ud_r2P, peval_padd, peval_pmul, peval_xP env _ (by norm_num : (0 : ℕ) < 4),
    peval_xP env _ (by norm_num : (1 : ℕ) < 4), peval_xP env _ (by norm_num : (2 : ℕ) < 4),
    peval_xP env _ (by norm_num : (3 : ℕ) < 4), r2E]
  ring

theorem peval_clearW (hw : env 4 * r2E env = 1) (d : Poly) (hd : ∀ t ∈ d, wPow t.1 ≤ 4) :
    peval env (clearW 4 d) = r2E env ^ 4 * peval env d := by
  unfold clearW
  rw [peval_foldl_padd, peval_nil, zero_add]
  induction d with
  | nil => simp
  | cons t d ih =>
    rw [List.map_cons, List.sum_cons, ih fun t' ht' => hd t' (List.mem_cons_of_mem _ ht'), peval_cons]
    have ht := hd t List.mem_cons_self
    rw [peval_pmul, peval_ppow, peval_r2P, peval_cons, peval_nil, add_zero, monoEval_wSplit env t.1]
    have e : r2E env ^ 4 = r2E env ^ (4 - wPow t.1) * r2E env ^ wPow t.1 := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    rw [e]
    have e2 : r2E env ^ wPow t.1 * env 4 ^ wPow t.1 = 1 := by rw [← mul_pow, mul_comm, hw, one_pow]
    linear_combination (-(↑t.2 * monoEval env (dropW t.1) * r2E env ^ (4 - wPow t.1))) * e2

theorem peval_of_checkDiff (hw : env 4 * r2E env = 1) (d : Poly) (h : checkDiff d = true) : peval env d = 0 := by
  simp only [ud_checkDiff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have e := peval_clearW env hw d h.1
  rw [h.2, peval_nil] at e
  have hr : r2E env ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hw
    exact zero_ne_one hw
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 4 hr)

/-- **The certificate**: wherever `w|x|² = 1`, the integrand of Comp is the claimed form. -/
theorem integrand_eq_target (hw : env 4 * r2E env = 1) : peval env integrand = peval env target := by
  have h := peval_of_checkDiff env hw _ (show checkOf pieces = true from check_true)
  rw [peval_padd, peval_pneg] at h
  unfold integrand
  linarith

end YMFlow.M3.Proofs.TablePoint
