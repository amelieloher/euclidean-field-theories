module

public import YMFlow.M456.Proofs.LinearSolution.Resid
public import YMFlow.M456.Proofs.LinearSolution.Lie
public import YMFlow.M456.Statements.Local
public import YMFlow.M2.Statements.Linear
public import Mathlib.Analysis.Complex.Exponential
public import YMFlow.Lib.Torus.PF1

/-!
# Constants and reductions (x.linearsolution, steps 1 and 7 of the notes)

* `kdata_of_body`: the clauses `KData` from l.km's `Body`;
* `op_toReal_le`: `‖K_m‖ ≤ λ_*`; `chi_of_poly`: the decay of `χ_j` from x.filters;
* `resid_reduce`, `transfer_reduce`: the Lie fields `f_{p,u_a}` reduce to the real fields `curl* 1_p`;
* the rates `j⁻⁴ ≤ (2j₀)⁴r⁻⁴` and `e^{-cr} ≤ 24(cr)⁻⁴`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.M456

namespace YMFlow.M456.Proofs.LinearSolution

variable {N : ℕ}

theorem exp_neg_le {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 24 / x ^ 4 := by
  have h := Real.pow_div_factorial_le_exp _ hx.le 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by positivity) (by rw [inv_div]; exact h)

theorem nat_div_bound {r j₀ : ℕ} (hj₀ : 1 ≤ j₀) (hr : 2 * j₀ ≤ r) :
    2 ≤ r / j₀ ∧ (r : ℝ) ≤ 2 * j₀ * (r / j₀ : ℕ) := by
  have h2 : 2 ≤ r / j₀ := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  refine ⟨h2, ?_⟩
  have h1 := Nat.div_add_mod r j₀
  have h3 := Nat.mod_lt r (by omega : j₀ > 0)
  have h4 : r ≤ 2 * j₀ * (r / j₀) := by nlinarith
  exact_mod_cast h4

theorem box_rate {j r j₀ : ℕ} (hjr : (r : ℝ) ≤ 2 * j₀ * j) (hr : 0 < r) {A c b : ℝ} (hA : 0 ≤ A)
    (hc : 0 < c) (hb : 0 < b) :
    A / ((j : ℝ) ^ 2 * c * b) ^ 2 ≤ A * (2 * j₀) ^ 4 / (c * b) ^ 2 * (r : ℝ) ^ (-4 : ℤ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj : (0 : ℝ) < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hjr; linarith
    · exact_mod_cast h
  rw [_root_.zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (r : ℝ) ^ 4 ≤ (2 * j₀ * j) ^ 4 := pow_le_pow_left₀ hr'.le hjr 4
  have e : A * (2 * (j₀ : ℝ)) ^ 4 * ((j : ℝ) ^ 2 * c * b) ^ 2 = A * ((c * b) ^ 2 * (2 * j₀ * j) ^ 4) := by
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (by positivity)) hA

theorem tail_rate {CF cf : ℝ} (hCF : 0 ≤ CF) (hcf : 0 < cf) {r : ℕ} (hr : 0 < r) :
    CF * Real.exp (-(cf * r)) ≤ 24 * CF / cf ^ 4 * (r : ℝ) ^ (-4 : ℤ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h := exp_neg_le (mul_pos hcf hr')
  rw [_root_.zpow_neg, zpow_ofNat]
  calc CF * Real.exp (-(cf * r)) ≤ CF * (24 / (cf * r) ^ 4) := mul_le_mul_of_nonneg_left h hCF
    _ = 24 * CF / cf ^ 4 * ((r : ℝ) ^ 4)⁻¹ := by field_simp

theorem L1_restrict {A : Field ℤ ℝ} (hA : Lib.Torus.L1 A) (r : ℕ) : Lib.Torus.L1 (restrictBox r A) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => by
    by_cases h : InBox r e <;> simp [restrictBox, h]) hA

theorem cov_row (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (q : Plaq ℤ) (e : Link ℤ) :
    Summable fun f => covKernel Y e f * curlTest q f :=
  (summable_curlTest_mul q fun f => covKernel Y e f).congr fun _ => mul_comm _ _

variable {K : Kern} {c CK S : ℝ}

theorem KData.polyKern_eq (KD : Lib.Torus.KData K c CK S) (ψ : ℝ[X]) (q : Plaq ℤ) (ξ : Lie N) :
    polyKern K ψ (testField q ξ) = sF (Gq K ψ q) ξ :=
  polyApply_smul_const K {A | Lib.Torus.L1 A} (fun _ hb => KD.good.act_L1 hb)
    (fun _ hb e => KD.good.row_summable hb e) _ (Lib.Torus.L1_curlTest q) ξ ψ

theorem resid_reduce (KD : Lib.Torus.KData K c CK S) (ψ : ℝ[X]) (q : Plaq ℤ) {ξ : Lie N} (hξ : ‖ξ‖ = 1)
    (r : ℕ) :
    lieInner (testField q ξ) ((covKernel fun k => K.transInv k).act (testField q ξ)) -
        2 * lieInner (testField q ξ) (restrictBox r (polyKern K ψ (testField q ξ))) +
        lieInner (restrictBox r (polyKern K ψ (testField q ξ)))
          (K.act (restrictBox r (polyKern K ψ (testField q ξ)))) =
      l2inner (curlTest q) ((covKernel fun k => K.transInv k).act (curlTest q)) -
        2 * l2inner (curlTest q) (restrictBox r (Gq K ψ q)) +
        l2inner (restrictBox r (Gq K ψ q)) (K.act (restrictBox r (Gq K ψ q))) := by
  have hGt := L1_restrict ((YMFlow.M456.Proofs.LinearSolution.KData.L1_G KD) ψ q) r
  have h1 : inner ℝ ξ ξ = 1 := by rw [real_inner_self_eq_norm_sq, hξ]; norm_num
  rw [(YMFlow.M456.Proofs.LinearSolution.KData.polyKern_eq KD), restrictBox_smul_const, testField_eq, act_smul_const _ _ _ (cov_row _ q),
    act_smul_const _ _ _ (KD.good.row_summable hGt), lieInner_smul_const, lieInner_smul_const,
    lieInner_smul_const, h1]
  ring

theorem transfer_reduce (KD : Lib.Torus.KData K c CK S) (ψ : ℝ[X]) (q q' : Plaq ℤ) (ξ ξ' : Lie N) (r : ℕ) :
    lieInner (testField q' ξ') (restrictBox r (polyKern K ψ (testField q ξ)) -
        (covKernel fun k => K.transInv k).act (testField q ξ)) =
      l2inner (curlTest q') (restrictBox r (Gq K ψ q) -
        (covKernel fun k => K.transInv k).act (curlTest q)) * inner ℝ ξ' ξ := by
  rw [(YMFlow.M456.Proofs.LinearSolution.KData.polyKern_eq KD), restrictBox_smul_const, testField_eq q, act_smul_const _ _ _ (cov_row _ q),
    sF_sub, testField_eq q', lieInner_smul_const]

theorem final_le {P B1 B3 X Y R τ CK CF E : ℝ} (hP : 0 ≤ P) (hB1 : 0 ≤ B1) (hB3 : 0 ≤ B3)
    (hY : 0 ≤ Y) (hR : 0 ≤ R) (hE : 0 ≤ E) (hCK : 0 ≤ CK) (hCF : 0 ≤ CF) (hX : X ≤ Y * R)
    (hτ : τ ≤ E * R) (hτ2 : τ ^ 2 ≤ CF * (E * R)) :
    P * (B1 * X) + 32 * CK * τ ^ 2 ≤ (P * (B1 + B3) * Y + (32 * CK * CF + 8) * E) * R ∧
      P * (B3 * X) + 8 * τ ≤ (P * (B1 + B3) * Y + (32 * CK * CF + 8) * E) * R := by
  have h1 := mul_le_mul_of_nonneg_left hX (mul_nonneg hP hB1)
  have h3 := mul_le_mul_of_nonneg_left hX (mul_nonneg hP hB3)
  have h2 := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ 32 * CK)
  have n1 : 0 ≤ P * B1 * Y * R := by positivity
  have n3 : 0 ≤ P * B3 * Y * R := by positivity
  have n4 : 0 ≤ 32 * CK * CF * E * R := by positivity
  have n5 : 0 ≤ E * R := by positivity
  constructor <;> nlinarith

end YMFlow.M456.Proofs.LinearSolution
