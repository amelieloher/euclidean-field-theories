module
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Symmetry
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.Lattice
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.Paper.Defs.S9
public import YMFlow.M2.Proofs.Remainder.EvLocal
public import YMFlow.Lib.OneStep.XU1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs07
public import YMFlow.Lib.OneStep.XS1
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.PJ3
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus08

/-!
# (e.everyfield) for the E-block of `S̄_m`

The term `i = ((σ, X), (e₀, y))` contributes, by M1 `CoverTerms.sum_le` with `D = 0` and `u = d(X) + 1`,
at most `M (2 + d(X))^{4j} s^{j+1} κ_i Σ_{l ≤ j+1} ‖D^l E_X‖`. With `d(X) ≤ (log β)^5`, `s ≤ 2`,
`c s ≤ 2τ` (from `c ≤ τ β^{1/2}`) and `R ≤ d(X) + 1` this is at most
`Q e^{-cR/(1+(log β)²)} κ_i Σ_l e^{c d(X)/(log β)²} τ^l ‖D^l E_X‖`, and `E_bound` with the count of
`ECount` gives `24 Q e^{-cR/(1+(log β)²)}`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem e_poly_le {β d : ℝ} (hβ : 3 ≤ β) (hd0 : 0 ≤ d) (hd : d ≤ Real.log β ^ 5) {j : ℕ}
    (hj : j < 6) : (1 + (d + 1)) ^ ((0 : ℝ) + 4 * (j : ℝ)) ≤ 3 ^ 20 * β ^ 100 := by
  have hβ1 : (1 : ℝ) ≤ β := by linarith
  have hl0 : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hlb : Real.log β ≤ β := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h5 : Real.log β ^ 5 ≤ β ^ 5 := pow_le_pow_left₀ hl0 hlb 5
  have hb5 : 1 ≤ β ^ 5 := one_le_pow₀ hβ1
  have ha1 : 1 ≤ 1 + (d + 1) := by linarith
  have ha : 1 + (d + 1) ≤ 3 * β ^ 5 := by linarith
  have e4 : (0 : ℝ) + 4 * (j : ℝ) = ((4 * j : ℕ) : ℝ) := by push_cast; ring
  rw [e4, Real.rpow_natCast]
  calc (1 + (d + 1)) ^ (4 * j) ≤ (1 + (d + 1)) ^ 20 := pow_le_pow_right₀ ha1 (by omega)
    _ ≤ (3 * β ^ 5) ^ 20 := pow_le_pow_left₀ (by linarith) ha 20
    _ = 3 ^ 20 * β ^ 100 := by ring

theorem e_s_le {s τ c : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hc : 0 < c) (hτ : c * s ≤ 2 * τ)
    {j l : ℕ} (hl : l ≤ j + 1) (hj : j < 6) : s ^ (j + 1) ≤ (max 2 (2 / c)) ^ 6 * τ ^ l := by
  set q := max 2 (2 / c)
  have hq1 : 1 ≤ q := le_trans (by norm_num) (le_max_left _ _)
  have hsq : s ≤ q := hs2.trans (le_max_left _ _)
  have hτ0 : 0 ≤ τ := by nlinarith
  have hsτ : s ≤ q * τ := by
    have h1 : s ≤ (2 / c) * τ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0)
  calc s ^ (j + 1) = s ^ (j + 1 - l) * s ^ l := by rw [← pow_add]; congr 1; omega
    _ ≤ q ^ (j + 1 - l) * (q * τ) ^ l :=
        mul_le_mul (pow_le_pow_left₀ hs0 hsq _) (pow_le_pow_left₀ hs0 hsτ _) (by positivity)
          (by positivity)
    _ = q ^ (j + 1) * τ ^ l := by
        rw [mul_pow, ← mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ q ^ 6 * τ ^ l :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (by omega)) (by positivity)

theorem e_exp_le {c R d ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hR : R ≤ d + 1) :
    1 ≤ Real.exp c * Real.exp (-(c * R) / (1 + ℓ)) * Real.exp (c * d / ℓ) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.one_le_exp
  have h1 : c * R / (1 + ℓ) ≤ c * (d + 1) / (1 + ℓ) :=
    div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  have h2 : c * (d + 1) / (1 + ℓ) = c * d / (1 + ℓ) + c / (1 + ℓ) := by ring
  have h3 : c * d / (1 + ℓ) ≤ c * d / ℓ :=
    div_le_div_of_nonneg_left (by positivity) hℓ (by linarith)
  have h4 : c / (1 + ℓ) ≤ c := div_le_self hc.le (by linarith)
  have e : -(c * R) / (1 + ℓ) = -(c * R / (1 + ℓ)) := by ring
  rw [e]
  linarith

/-- The sum of the constants of M1 `CoverTerms.sum_le` for `j < 6`. -/
def Mtot (Cm : ℝ) : ℝ := ∑ j ∈ Finset.range 6, Lib.OneStep.Mconst 1 Cm j

theorem Mtot_nonneg {Cm : ℝ} (hCm : 0 ≤ Cm) : 0 ≤ Mtot Cm :=
  Finset.sum_nonneg fun _ _ => Lib.OneStep.Mconst_nonneg hCm _

theorem Mconst_le_tot {Cm : ℝ} (hCm : 0 ≤ Cm) {j : ℕ} (hj : j < 6) : Lib.OneStep.Mconst 1 Cm j ≤ Mtot Cm :=
  Finset.single_le_sum (f := fun j => Lib.OneStep.Mconst 1 Cm j) (fun _ _ => Lib.OneStep.Mconst_nonneg hCm _)
    (Finset.mem_range.2 hj)

theorem e_coef_le {β c R s τ : ℝ} {d : ℕ} (hβ : 3 ≤ β) (hc : 0 < c)
    (hR : R ≤ (d : ℝ) + 1) (hd : (d : ℝ) ≤ Real.log β ^ 5) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hτ : c * s ≤ 2 * τ) {M M' : ℝ} (hM : 0 ≤ M) (hMM : M ≤ M') {j l : ℕ} (hj : j < 6)
    (hl : l ≤ j + 1) :
    M * (1 + ((d + 1 : ℕ) : ℝ)) ^ ((0 : ℝ) + 4 * (j : ℝ)) * s ^ (j + 1) ≤
      (M' * 3 ^ 20 * β ^ 100 * (max 2 (2 / c)) ^ 6 * Real.exp c) *
        Real.exp (-(c * R) / (1 + Real.log β ^ 2)) *
        (Real.exp (c * d / Real.log β ^ 2) * τ ^ l) := by
  have hτ0 : 0 ≤ τ := by nlinarith
  have hl1 : 0 < Real.log β := Real.log_pos (by linarith)
  have hP := e_poly_le hβ (Nat.cast_nonneg d) hd hj
  have hS := e_s_le hs0 hs2 hc hτ hl hj
  have hE := e_exp_le (R := R) hc (by positivity : 0 < Real.log β ^ 2) (Nat.cast_nonneg d) hR
  push_cast
  set P := (1 + ((d : ℝ) + 1)) ^ ((0 : ℝ) + 4 * (j : ℝ))
  set q := max 2 (2 / c)
  have hP0 : 0 ≤ P := by positivity
  have hX : 0 ≤ (3 : ℝ) ^ 20 * β ^ 100 := by positivity
  have hY : 0 ≤ q ^ 6 * τ ^ l := by positivity
  have hM' : 0 ≤ M' := hM.trans hMM
  calc M * P * s ^ (j + 1) ≤ M' * (3 ^ 20 * β ^ 100) * (q ^ 6 * τ ^ l) * 1 := by
        rw [mul_one]
        exact mul_le_mul (mul_le_mul hMM hP hP0 hM') hS (by positivity) (by positivity)
    _ ≤ M' * (3 ^ 20 * β ^ 100) * (q ^ 6 * τ ^ l) * (Real.exp c *
          Real.exp (-(c * R) / (1 + Real.log β ^ 2)) * Real.exp (c * d / Real.log β ^ 2)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- The constant `Q` of the E-block. -/
def eQ (F : Flow K) (m : ℕ) (Cm : ℝ) : ℝ :=
  Mtot Cm * 3 ^ 20 * F.βs m ^ 100 * (max 2 (2 / K.c)) ^ 6 * Real.exp K.c

theorem eQ_nonneg (F : Flow K) (m : ℕ) (hm : F.Def m) {Cm : ℝ} (hCm : 0 ≤ Cm) : 0 ≤ eQ F m Cm := by
  have hβ := (F.adm m hm).three_le
  have := Mtot_nonneg hCm
  unfold eQ
  have : 0 ≤ max 2 (2 / K.c) := le_trans (by norm_num) (le_max_left _ _)
  positivity

/-- The weight of `E_X` in `E_bound`, summed over the orders `1 ≤ l ≤ j+1`. -/
def eW (F : Flow K) (m : ℕ) (hm : F.Def m) (j : ℕ) (X : Finset (Link (Torus (F.side m)))) : ℝ≥0∞ :=
  ∑ l ∈ Finset.Icc 1 (j + 1), ENNReal.ofReal (Real.exp (K.c * sdiam X / Real.log (F.βs m) ^ 2) *
    (F.adm m hm).τ ^ l) * supDeriv ((F.adm m hm).E X) X l

theorem eW_count (F : Flow K) (m : ℕ) (hm : F.Def m) {j : ℕ} (hj : j < 6)
    (e' : Link (Torus (F.side m))) :
    ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X), eW F m hm j X ≤ 6 := by
  unfold eW
  rw [Finset.sum_comm]
  have hβ := (F.adm m hm).three_le
  have hc := (F.adm m hm).W.c_pos
  have h1 : F.βs m ^ (-1 - K.c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  calc _ ≤ ∑ _l ∈ Finset.Icc 1 (j + 1), (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl6 : l ≤ 6 := by simp only [Finset.mem_Icc] at hl; omega
        exact ((F.adm m hm).E_bound e' l hl6).trans (ENNReal.ofReal_le_one.2 h1)
    _ = ((j + 1 : ℕ) : ℝ≥0∞) := by simp
    _ ≤ 6 := by exact_mod_cast (show j + 1 ≤ 6 by omega)

theorem e_term_le (F : Flow K) (m : ℕ) (hm : F.Def m) {Cm : ℝ} (hCm : 0 ≤ Cm) {s : ℝ}
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hτ : K.c * s ≤ 2 * (F.adm m hm).τ) {R : ℝ}
    {j : ℕ} (hj : j < 6) (i : Lib.Misc.EIdx F m) (hRi : R ≤ (sdiam i.1.2.1 : ℝ) + 1) :
    ENNReal.ofReal (Lib.OneStep.Mconst 1 Cm j * (1 + ((sdiam i.1.2.1 + 1 : ℕ) : ℝ)) ^ ((0 : ℝ) + 4 * (j : ℝ)) *
        s ^ (j + 1)) * Lib.OneStep.Dsum (Lib.Misc.eG F m hm i) (Lib.Misc.eT F m i) (j + 1) ≤
      ENNReal.ofReal (eQ F m Cm * Real.exp (-(K.c * R) / (1 + Real.log (F.βs m) ^ 2))) *
        (ENNReal.ofReal (Lib.Misc.eCoef F m i) * eW F m hm j i.1.2.1) := by
  have hβ := (F.adm m hm).three_le
  have hc := (F.adm m hm).W.c_pos
  have hQ := eQ_nonneg F m hm hCm
  unfold Lib.OneStep.Dsum eW
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨_, hl2⟩ := Finset.mem_Icc.1 hl
  have hreal := e_coef_le hβ hc hRi i.1.2.2.1 hs0 hs2 hτ (Lib.OneStep.Mconst_nonneg hCm j)
    (Mconst_le_tot hCm hj) hj hl2
  calc _ ≤ ENNReal.ofReal (Lib.OneStep.Mconst 1 Cm j * (1 + ((sdiam i.1.2.1 + 1 : ℕ) : ℝ)) ^
          ((0 : ℝ) + 4 * (j : ℝ)) * s ^ (j + 1)) *
        (ENNReal.ofReal (Lib.Misc.eCoef F m i) * supDeriv ((F.adm m hm).E i.1.2.1) i.1.2.1 l) :=
        mul_le_mul' le_rfl (Lib.Misc.eG_supDeriv_le F m hm i l (by omega))
    _ ≤ ENNReal.ofReal (eQ F m Cm * Real.exp (-(K.c * R) / (1 + Real.log (F.βs m) ^ 2)) *
          (Real.exp (K.c * (sdiam i.1.2.1 : ℕ) / Real.log (F.βs m) ^ 2) * (F.adm m hm).τ ^ l)) *
        (ENNReal.ofReal (Lib.Misc.eCoef F m i) * supDeriv ((F.adm m hm).E i.1.2.1) i.1.2.1 l) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

/-- **(e.everyfield) for the E-block** of `S̄_m` at the scale `0 < s ≤ 2β_m^{-1/2}`. -/
theorem e_every (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (s : ℝ) (hs0 : 0 < s) (hs : s ≤ 2 * F.βs m ^ (-(1 : ℝ) / 2))
    (A : Field ℤ (Lie N)) (e₁ : Link ℤ) (R : ℝ) {j : ℕ} (hj : j < 6) :
    M2.everyFieldSumFam (Lib.Misc.eDecomp F m hm s).term A e₁ R j ≤
      ENNReal.ofReal (eQ F m Cm * Real.exp (-(K.c * R) / (1 + Real.log (F.βs m) ^ 2)) * 24) := by
  classical
  have hβ := (F.adm m hm).three_le
  have hCm : 0 ≤ Cm := by linarith [hC.1]
  have hs2 : s ≤ 2 := by
    have : F.βs m ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    linarith
  have hτ := Lib.Misc.c_s_le_tau F m hm hs
  refine (everyFieldSumFam_le _ A e₁ R j).trans ?_
  set P : Lib.Misc.EIdx F m → Prop := fun i => e₁ ∈ Lib.Misc.eT F m i ∧ ∃ f ∈ Lib.Misc.eT F m i, R ≤ (ldist e₁ f : ℝ)
    with hP
  rw [Lib.Series.everyFieldSum_eq (Lib.Misc.eDecomp F m hm s) A e₁ R j P (fun i => Iff.rfl)]
  have hu := Lib.Misc.eT_sdiam_le F m
  refine ((Lib.OneStep.CoverTerms.sum_le (Lib.Misc.coverTerms_e F m hm s)) hS hC hs0 hs2 (by omega) 0 le_rfl A e₁ P
    (fun i => sdiam i.1.2.1 + 1) hu (fun i => (Lib.Graphs.card_le_sdiam_int _).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by have := hu i; omega) 4)))).trans ?_
  set Ex := Real.exp (-(K.c * R) / (1 + Real.log (F.βs m) ^ 2)) with hEx
  have hA : ∀ i : Lib.Misc.EIdx F m, (if (P i ∧ e₁ ∈ Lib.Misc.eT F m i) then
      ENNReal.ofReal (Lib.OneStep.Mconst 1 Cm j * (1 + ((sdiam i.1.2.1 + 1 : ℕ) : ℝ)) ^
        ((0 : ℝ) + 4 * (j : ℝ)) * s ^ (j + 1)) * Lib.OneStep.Dsum (Lib.Misc.eG F m hm i) (Lib.Misc.eT F m i) (j + 1) else 0) ≤
      ENNReal.ofReal (eQ F m Cm * Ex) *
        (ENNReal.ofReal (Lib.Misc.eCoef F m i) * (if e₁ ∈ Lib.Misc.eT F m i then eW F m hm j i.1.2.1 else 0)) := by
    intro i
    by_cases h1 : P i ∧ e₁ ∈ Lib.Misc.eT F m i
    · rw [if_pos h1, if_pos h1.2]
      obtain ⟨⟨he, f, hf, hRf⟩, _⟩ := h1
      have hd : ((ldist e₁ f : ℕ) : ℝ) ≤ ((sdiam i.1.2.1 + 1 : ℕ) : ℝ) :=
        Nat.cast_le.2 ((Lib.Torus.ldist_le_sdiam he hf).trans (hu i))
      push_cast at hd
      exact e_term_le F m hm hCm hs0.le hs2 hτ hj i (hRf.trans hd)
    · rw [if_neg h1]
      exact bot_le
  calc _ ≤ ∑' i : Lib.Misc.EIdx F m, ENNReal.ofReal (eQ F m Cm * Ex) *
        (ENNReal.ofReal (Lib.Misc.eCoef F m i) * (if e₁ ∈ Lib.Misc.eT F m i then eW F m hm j i.1.2.1 else 0)) :=
        ENNReal.tsum_le_tsum hA
    _ = ENNReal.ofReal (eQ F m Cm * Ex) * ∑' i : Lib.Misc.EIdx F m,
        ENNReal.ofReal (Lib.Misc.eCoef F m i) * (if e₁ ∈ Lib.Misc.eT F m i then eW F m hm j i.1.2.1 else 0) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (eQ F m Cm * Ex) * (4 * 6) :=
        mul_le_mul' le_rfl (Lib.Misc.e_count F m e₁ (eW F m hm j) 6 (eW_count F m hm hj))
    _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (eQ_nonneg F m hm hCm) (Real.exp_pos _).le)]
        rw [ENNReal.ofReal_mul (eQ_nonneg F m hm hCm)]
        norm_num

end YMFlow.M2.Proofs.Remainder
