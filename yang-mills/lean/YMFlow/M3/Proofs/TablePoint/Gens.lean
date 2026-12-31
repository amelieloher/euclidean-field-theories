module

public import YMFlow.M3.Proofs.TablePoint.Calc
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
public import YMFlow.Lib.Misc.Misc10

/-!
# x.table.point, helper: the generators and their jets

The environment `envOf χ R x` gives the variables of Comp their values at `x`: `x₀..x₃`, `w = |x|⁻²`, `s = ς`,
`k_q = R^{-2q}χ^{(q)}(|x|²/R²)` (`kF`). The directions are `e_i` or `0` (`optDir`). The jets `jY`, `jW`, `jS`, `jK`,
`perpJ` of Comp are the jets of `y_a`, `|y|⁻²`, `ς(y)`, `k₁(y)`, `χ_R(y) - χ_R(x)`, `y^⊥_a`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

open scoped ContDiff

/-- The direction `e_i`, or `0`. -/
def optDir : Option (Fin 4) → Dir → ℝ
  | some i => Pi.single i 1
  | none => 0

/-- `k_q(y) = R^{-2q}χ^{(q)}(|y|²/R²)`, so that `χ^{⟨q⟩} = |y|^{2q}k_q`. -/
def kF (χ : ℝ → ℝ) (R : ℝ) (q : ℕ) (y : Dir → ℝ) : ℝ := ((R ^ 2)⁻¹) ^ q * iteratedDeriv q χ (esq y / R ^ 2)

/-- The values of the variables of Comp at `x`. -/
def envOf (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) (v : ℕ) : ℝ :=
  if h : v < 4 then x ⟨v, h⟩ else if v = 4 then (esq x)⁻¹ else if v = 5 then varsig R x else kF χ R (v - 5) x

variable (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ)

theorem envOf_x (a : Fin 4) : envOf χ R x a.val = x a := by simp [envOf, a.isLt]

theorem envOf_4 : envOf χ R x 4 = (esq x)⁻¹ := by simp [envOf]

theorem envOf_5 : envOf χ R x 5 = varsig R x := by simp [envOf]

theorem envOf_k (q : ℕ) (h1 : 1 ≤ q) : envOf χ R x (q + 5) = kF χ R q x := by
  simp only [envOf]
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

theorem chiBr_eq (q : ℕ) (y : Dir → ℝ) : chiBr χ R q y = esq y ^ q * kF χ R q y := by
  simp only [chiBr, kF, div_eq_mul_inv, mul_pow]
  ring

theorem esq_pos {y : Dir → ℝ} (hy : y ∈ U0) : 0 < esq y := by
  have : ∃ a, y a ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hy (funext h)
  obtain ⟨a, ha⟩ := this
  have h1 : 0 < y a ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun b => y b ^ 2) (fun b _ => sq_nonneg (y b))
    (Finset.mem_univ a))

theorem esq_eq (y : Dir → ℝ) : esq y = y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
  simp [esq, Fin.sum_univ_four, sq]

theorem dot_eq (y v : Dir → ℝ) : Lib.Misc.dot y v = y 0 * v 0 + y 1 * v 1 + y 2 * v 2 + y 3 * v 3 := by
  simp [Lib.Misc.dot, Fin.sum_univ_four]

/-! ## First derivatives -/

variable {u v y : Dir → ℝ}

theorem Sm_coord (a : Dir) : Sm (fun y => y a) := (contDiff_apply ℝ ℝ a).contDiffOn

theorem diff_coord (a : Dir) : DifferentiableAt ℝ (fun y : Dir → ℝ => y a) y :=
  (hasFDerivAt_apply a y).differentiableAt

theorem Dd_coord (a : Dir) : Dd u (fun y => y a) y = u a := by
  simp [Dd, (hasFDerivAt_apply a y).fderiv]

theorem Dd_comp {g : (Dir → ℝ) → ℝ} {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (g y))
    (hg : DifferentiableAt ℝ g y) : Dd u (fun y => φ (g y)) y = φ' * Dd u g y := by
  unfold Dd
  change fderiv ℝ (φ ∘ g) y u = _
  rw [(hφ.comp_hasFDerivAt y hg.hasFDerivAt).fderiv]
  simp

theorem Sm_esq : Sm esq := by
  have h : Sm (fun y : Dir → ℝ => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3) :=
    ((((Sm_coord 0).mul (Sm_coord 0)).add ((Sm_coord 1).mul (Sm_coord 1))).add
      ((Sm_coord 2).mul (Sm_coord 2))).add ((Sm_coord 3).mul (Sm_coord 3))
  exact h.congr fun y _ => esq_eq y

theorem diff_esq : DifferentiableAt ℝ esq y := by
  have h : esq = fun y : Dir → ℝ => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := funext esq_eq
  rw [h]
  fun_prop

theorem Dd_esq : Dd u esq y = 2 * Lib.Misc.dot y u := by
  have h : esq = fun y : Dir → ℝ => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := funext esq_eq
  rw [h]
  have d := fun a => diff_coord (y := y) a
  rw [Dd_add (by fun_prop) (by fun_prop), Dd_add (by fun_prop) (by fun_prop), Dd_add (by fun_prop) (by fun_prop),
    Dd_mul (d 0) (d 0), Dd_mul (d 1) (d 1), Dd_mul (d 2) (d 2), Dd_mul (d 3) (d 3)]
  simp only [Dd_coord, dot_eq]
  ring

theorem Sm_dot (v : Dir → ℝ) : Sm (fun y => Lib.Misc.dot y v) := by
  have h : Sm (fun y : Dir → ℝ => y 0 * v 0 + y 1 * v 1 + y 2 * v 2 + y 3 * v 3) := by
    unfold Sm
    fun_prop
  exact h.congr fun y _ => dot_eq y v

theorem Dd_dot (v : Dir → ℝ) : Dd u (fun y => Lib.Misc.dot y v) y = Lib.Misc.dot u v := by
  have h : (fun y => Lib.Misc.dot y v) = fun y : Dir → ℝ => v 0 * y 0 + v 1 * y 1 + v 2 * y 2 + v 3 * y 3 :=
    funext fun y => by rw [dot_eq]; ring
  rw [h]
  have d := fun a => diff_coord (y := y) a
  rw [Dd_add (by fun_prop) (by fun_prop), Dd_add (by fun_prop) (by fun_prop), Dd_add (by fun_prop) (by fun_prop),
    Dd_const_mul _ (d 0), Dd_const_mul _ (d 1), Dd_const_mul _ (d 2), Dd_const_mul _ (d 3)]
  simp only [Dd_coord, dot_eq]
  ring

theorem Sm_w : Sm (fun y => (esq y)⁻¹) := Sm_esq.inv fun _ hy => (esq_pos hy).ne'

theorem Dd_w (hy : y ∈ U0) : Dd u (fun y => (esq y)⁻¹) y = -2 * (Lib.Misc.dot y u * ((esq y)⁻¹ * (esq y)⁻¹)) := by
  have h0 := (esq_pos hy).ne'
  rw [Dd_comp (hasDerivAt_inv h0) diff_esq, Dd_esq]
  field_simp

theorem varsig_eq (hR : 0 < R) (hy : y ∈ U0) : varsig R y = (1 / 2 : ℝ) * Real.log (esq y) + -Real.log R := by
  have h0 := esq_pos hy
  rw [varsig, enorm4, Real.log_div (Real.sqrt_pos.mpr h0).ne' hR.ne', Real.log_sqrt h0.le]
  ring

theorem Sm_s (hR : 0 < R) : Sm (fun y => varsig R y) := by
  have h : Sm (fun y => (1 / 2 : ℝ) * Real.log (esq y) + -Real.log R) :=
    (Sm.const_mul _ (Sm_esq.log fun _ hy => (esq_pos hy).ne')).add (Sm.const _)
  exact h.congr fun y hy => varsig_eq R hR hy

theorem Dd_s (hR : 0 < R) (hy : y ∈ U0) : Dd u (fun y => varsig R y) y = Lib.Misc.dot y u * (esq y)⁻¹ := by
  have h0 := (esq_pos hy).ne'
  have hl : DifferentiableAt ℝ (fun y => Real.log (esq y)) y := diff_esq.log h0
  rw [Dd_congr (fun y hy => varsig_eq R hR hy) hy, Dd_add (hl.const_mul _) (differentiableAt_const _),
    Dd_const, Dd_const_mul _ hl, Dd_comp (Real.hasDerivAt_log h0) diff_esq, Dd_esq, add_zero]
  field_simp

variable {χ} in
theorem hasDerivAt_iter (hχ : ContDiff ℝ ∞ χ) (q : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv q χ) (iteratedDeriv (q + 1) χ s) s := by
  rw [iteratedDeriv_succ]
  have hd : Differentiable ℝ (iteratedDeriv q χ) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hχ.iterate_deriv q).differentiable (by simp)
  exact (hd s).hasDerivAt

theorem kF_eq (q : ℕ) : kF χ R q = fun y => ((R ^ 2)⁻¹) ^ q * iteratedDeriv q χ ((R ^ 2)⁻¹ * esq y) := by
  funext y
  rw [kF, div_eq_mul_inv, mul_comm (esq y)]

variable {χ} in
theorem Sm_k (hχ : ContDiff ℝ ∞ χ) (q : ℕ) : Sm (kF χ R q) := by
  rw [kF_eq]
  have h : ContDiff ℝ ∞ (iteratedDeriv q χ) := by
    rw [iteratedDeriv_eq_iterate]
    exact hχ.iterate_deriv q
  exact Sm.const_mul _ (h.comp_contDiffOn (Sm.const_mul _ Sm_esq))

variable {χ} in
theorem Dd_k (hχ : ContDiff ℝ ∞ χ) (q : ℕ) : Dd u (kF χ R q) y = 2 * (Lib.Misc.dot y u * kF χ R (q + 1) y) := by
  have hg : DifferentiableAt ℝ (fun y => (R ^ 2)⁻¹ * esq y) y := diff_esq.const_mul _
  have hc : DifferentiableAt ℝ (fun y => iteratedDeriv q χ ((R ^ 2)⁻¹ * esq y)) y :=
    (hasDerivAt_iter hχ q _).differentiableAt.comp y hg
  rw [kF_eq, Dd_const_mul _ hc, Dd_comp (hasDerivAt_iter hχ q _) hg, Dd_const_mul _ diff_esq, Dd_esq]
  simp only [kF_eq, pow_succ]
  ring

variable {χ} in
theorem diff_k (hχ : ContDiff ℝ ∞ χ) (q : ℕ) : DifferentiableAt ℝ (kF χ R q) y := by
  rw [kF_eq]
  exact ((hasDerivAt_iter hχ q _).differentiableAt.comp y (diff_esq.const_mul _)).const_mul _

theorem e0_eq (y : Dir → ℝ) : chiR χ R y - chiR χ R x = kF χ R 0 y + -chiR χ R x := by
  simp [chiR, kF, sub_eq_add_neg]

/-! ## The values of the jets -/

theorem peval_xO (i : Option (Fin 4)) : peval (envOf χ R x) (xO (i.map Fin.val)) = Lib.Misc.dot x (optDir i) := by
  rcases i with _ | i
  · simp [ud_xO_none, optDir, Lib.Misc.dot]
  · simp only [Option.map_some, ud_xO_some, optDir]
    rw [peval_xP _ _ i.isLt, envOf_x]
    simp [Lib.Misc.dot, Pi.single_apply]

theorem dot_optDir_optDir (i k : Option (Fin 4)) :
    Lib.Misc.dot (optDir i) (optDir k) = ((dd (i.map Fin.val) (k.map Fin.val) : ℚ) : ℝ) := by
  rcases i with _ | i <;> rcases k with _ | k
  · simp [Lib.Misc.dot, optDir, ud_dd_none]
  · simp [Lib.Misc.dot, optDir, ud_dd_none]
  · simp [Lib.Misc.dot, optDir, ud_dd_some_none]
  · fin_cases i <;> fin_cases k <;> simp [optDir, Lib.Misc.dot, ud_dd_some_some, ud_dl, Fin.sum_univ_four]

theorem optDir_apply (i : Option (Fin 4)) (a : Fin 4) : optDir i a = ((dOpt (i.map Fin.val) a.val : ℚ) : ℝ) := by
  rcases i with _ | i
  · simp [optDir, ud_dOpt_none]
  · fin_cases i <;> fin_cases a <;> simp [optDir, ud_dOpt_some, ud_dl]

end YMFlow.M3.Proofs.TablePoint
