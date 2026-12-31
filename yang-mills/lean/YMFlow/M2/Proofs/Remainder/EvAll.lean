module

public import YMFlow.M2.Proofs.Remainder.EvE
public import YMFlow.M2.Proofs.Remainder.EvSum
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Lib.Misc.PJ3
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep06

/-!
# (e.everyfield) for `S̄_m`, for local actions and for `𝓡_m`

The families `W̃_m` (M1 `Flow.Wterm`) are local terms with the rate `c` of the construction and constants
independent of `m` (`wLT`: the normalized family of the data, or of the canonical Wilson family for
`m = 0`). The blocks: `locDecomp` (`loc_everyFam`) and `eDecomp` (`e_every`); they are combined by
`everyFieldFam_sum` and `everyFieldFam_finSum`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The constants of the canonical Wilson family with the rate `c` of the construction. -/
def wB (K : Construction N ε) : ℕ → ℝ := Classical.choose (Lib.OneStep.exists_canonLT (N := N) K.c K.c_pos)

/-- Constants of all the families `W̃_m`. -/
def wCj (K : Construction N ε) : ℕ → ℝ := fun j =>
  max (2 * Real.exp K.c * wB K j) (2 * Real.exp K.c * K.Cj j)

/-- `W̃_m` as local terms with the rate `c` and the constants `wCj`. -/
def wLT {K : Construction N ε} (F : Flow K) : (m : ℕ) → F.Def m → LocalTerms N K.c (wCj K)
  | 0, _ => Lib.OneStep.widenLT (Lib.OneStep.normLT (Classical.choose (Classical.choose_spec
      (Lib.OneStep.exists_canonLT (N := N) K.c K.c_pos)))) (wCj K) (fun _ => le_max_left _ _)
  | m + 1, hm => Lib.OneStep.widenLT (Lib.OneStep.normLT (F.data m hm).W) (wCj K) (fun _ => le_max_right _ _)

theorem wLT_a {K : Construction N ε} (F : Flow K) : ∀ (m : ℕ) (hm : F.Def m),
    (wLT F m hm).a = F.Wterm m hm
  | 0, _ => by
      simp only [wLT, Lib.OneStep.widenLT_a, Lib.OneStep.normLT_a, Flow.Wterm]
      rw [Classical.choose_spec (Classical.choose_spec (Lib.OneStep.exists_canonLT (N := N) K.c K.c_pos))]
  | _ + 1, _ => rfl

variable {K : Construction N ε}

theorem sbar_inl (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) :
    (fun t => F.sbarTerm m hm s (Sum.inl t)) = (locDecomp (wLT F m hm) (F.βs m) s).term := by
  funext t A
  rw [locDecomp_term, wLT_a]
  rfl

theorem sbar_inr (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) :
    (fun i => F.sbarTerm m hm s (Sum.inr i)) = (Lib.Misc.eDecomp F m hm s).term := by
  funext i A
  exact Lib.Misc.sbarTerm_inr F m hm s i A

theorem rem_inl (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') :
    (fun t => F.remTerm m hm q W (Sum.inl t)) =
      (locDecomp (wLT F m hm) (F.βs m) (F.βs m ^ (-(1 : ℝ) / 2))).term := by
  funext t A
  rw [locDecomp_term, wLT_a]
  rfl

theorem rem_inr_inl (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') :
    (fun i => F.remTerm m hm q W (Sum.inr (Sum.inl i))) =
      (Lib.Misc.eDecomp F m hm (F.βs m ^ (-(1 : ℝ) / 2))).term := by
  funext i A
  exact Lib.Misc.remTerm_inl_inr F m hm q W i A

theorem rem_inr_inr (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (h : Fin (q + 1)) :
    (fun t => F.remTerm m hm q W (Sum.inr (Sum.inr (h, t)))) =
      (locDecomp (W h).toLocalTerms (-(F.βs m ^ ((1 : ℝ) - h))) (F.βs m ^ (-(1 : ℝ) / 2))).term := by
  funext t A
  rw [locDecomp_term, neg_mul]
  rfl

/-- The constant of the block `W̃_m`. -/
def Cw (K : Construction N ε) (Cm : ℝ) : ℝ := max 1 (64 * Lib.OneStep.CWtot K.c Cm (wCj K))

theorem Cw_nonneg (K : Construction N ε) (Cm : ℝ) : 0 ≤ Cw K Cm :=
  le_trans zero_le_one (le_max_left _ _)

theorem wt_everyFam (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (s : ℝ) (hs0 : 0 < s) (hs2 : s ≤ 2) :
    M2.EveryFieldFam (K.c / 2) (Cw K Cm) (F.βs m) (locDecomp (wLT F m hm) (F.βs m) s).term := by
  have hβ := (F.adm m hm).three_le
  refine loc_everyFam hS hC (wLT F m hm) (F.βs m) s (F.βs m) 64 hβ hs0 hs2 fun j hj => ?_
  have hβ0 : 0 < F.βs m := by linarith
  rw [abs_of_pos hβ0]
  have h64 : s ^ (j + 1) ≤ 64 :=
    (pow_le_pow_left₀ hs0.le hs2 _).trans (by
      calc (2 : ℝ) ^ (j + 1) ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 64 := by norm_num)
  rw [mul_comm 64]
  exact mul_le_mul_of_nonneg_left h64 hβ0.le

/-- The constant of the E-block. -/
def Ce (K : Construction N ε) (Cm : ℝ) : ℝ :=
  max 100 (24 * (Mtot Cm * 3 ^ 20 * (max 2 (2 / K.c)) ^ 6 * Real.exp K.c))

theorem Ce_nonneg (K : Construction N ε) (Cm : ℝ) : 0 ≤ Ce K Cm :=
  le_trans (by norm_num) (le_max_left _ _)

theorem e_everyFam (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (s : ℝ) (hs0 : 0 < s) (hs : s ≤ 2 * F.βs m ^ (-(1 : ℝ) / 2)) :
    M2.EveryFieldFam (K.c / 2) (Ce K Cm) (F.βs m) (Lib.Misc.eDecomp F m hm s).term := by
  have hβ := (F.adm m hm).three_le
  have hβ1 : (1 : ℝ) ≤ F.βs m := by linarith
  have hCm : 0 ≤ Cm := by linarith [hC.1]
  have hc := K.c_pos
  have hs2 : s ≤ 2 := by
    have : F.βs m ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
    linarith
  refine ⟨(Lib.OneStep.CoverTerms.smoothSlices (Lib.Misc.coverTerms_e F m hm s)) hS hC hs0 hs2, fun A e R hR j hj => ?_⟩
  refine (e_every hS hC F m hm s hs0 hs A e R hj).trans (ENNReal.ofReal_le_ofReal ?_)
  set β := F.βs m
  set Q0 := 24 * (Mtot Cm * 3 ^ 20 * (max 2 (2 / K.c)) ^ 6 * Real.exp K.c) with hQ0
  have hq : 0 ≤ max 2 (2 / K.c) := le_trans (by norm_num) (le_max_left _ _)
  have hQ : 0 ≤ Q0 := by
    have := Mtot_nonneg hCm
    positivity
  have e1 : eQ F m Cm * Real.exp (-(K.c * R) / (1 + Real.log β ^ 2)) * 24 =
      Q0 * β ^ (100 : ℝ) * Real.exp (-(K.c * R) / (1 + Real.log β ^ 2)) := by
    have : β ^ (100 : ℝ) = β ^ (100 : ℕ) := by exact_mod_cast Real.rpow_natCast β 100
    rw [this, hQ0]
    unfold eQ
    ring
  rw [e1]
  have hβ0 : 0 < β := by linarith
  have hCe := Ce_nonneg K Cm
  exact mul_le_mul (mul_le_mul (le_max_right _ _)
    (Real.rpow_le_rpow_of_exponent_le hβ1 (le_max_left _ _)) (by positivity) hCe)
    (exp_rate_le (by linarith) hR (sq_nonneg _)) (Real.exp_pos _).le (by positivity)

/-- (e.everyfield) for the terms of `S̄_m(exp(sA))`, `0 ≤ s ≤ 2β_m^{-1/2}`. -/
theorem sbar_everyFam (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 2 * F.βs m ^ (-(1 : ℝ) / 2)) :
    M2.EveryFieldFam (K.c / 2) (Cw K Cm + Ce K Cm) (F.βs m) (F.sbarTerm m hm s) := by
  have hβ := (F.adm m hm).three_le
  rcases hs0.lt_or_eq with hs0 | hs0
  · have hs2 : s ≤ 2 := by
      have : F.βs m ^ (-(1 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      linarith
    have h1 := wt_everyFam hS hC F m hm s hs0 hs2
    have h2 := e_everyFam hS hC F m hm s hs0 hs
    rw [← sbar_inl] at h1
    rw [← sbar_inr] at h2
    exact everyFieldFam_sum h1 h2 (by linarith) (Cw_nonneg K Cm) (Ce_nonneg K Cm)
  · subst hs0
    refine everyFieldFam_const _ _ _ _ fun i A A' => ?_
    rcases i with t | ⟨⟨σ, X⟩, e₀, y⟩ <;> simp [Flow.sbarTerm]

end YMFlow.M2.Proofs.Remainder
