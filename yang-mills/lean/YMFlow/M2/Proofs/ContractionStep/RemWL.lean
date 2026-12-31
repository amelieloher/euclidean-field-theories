module

public import YMFlow.M2.Proofs.ContractionStep.Build
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# p.contraction: the remainder of a level as a weakly local action, and its derivatives

`remWL` is the weakly local action (`WeaklyLocal`) whose terms are the terms of `𝓡_m` with a
nonconstant dependence (and zeros). Its derivatives are the sums of the termwise derivatives of `𝓡_m`,
and its Gaussian expectations `gaussDeriv` are the sums of `remGaussTerm` over the terms of `𝓡_m`
(the expectation over the realization of `Z_m`); the domain `GaussDerivDomain` follows from the
summability of `OnestepSummable`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

section RemWL

variable (hT : M2.Remainder.Terms N ε K) (hE : M2.Remainder.EveryFieldRem N ε K) (F : Flow K) (m : ℕ)
  (hm : F.Def m) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c' Cj')

/-- **The remainder `𝓡_m` as a weakly local action with parameter `β_m`.** -/
def remWL : WeaklyLocal N (F.βs m) where
  a := aR hT F m hm W
  dep := aFun_dep (sF_ne F hm) (GT_dep hT F m hm W)
  gauge := aFun_gauge fun τ => (gT_spec hT F m hm W).2.1 _
  smooth := aFun_smooth fun τ => (YT_spec hT F m hm W τ).2
  symm := aR_symm hT F m hm W
  decay := by
    obtain ⟨c, C, hc, hC, h⟩ := hE q c' Cj'
    exact ⟨c, C, hc, hC, aR_hasDecay hT F m hm W (h F m hm W)⟩

theorem remWL_hasDecay {c C : ℝ} (h : EveryFieldFam c C (F.βs m) (F.remTerm m hm q W)) :
    (remWL hT hE F m hm W).HasDecay c C :=
  aR_hasDecay hT F m hm W h

/-- The abbreviations of the construction. -/
abbrev DR := Dset (sF F m) (GT hT F m hm W) (YT hT F m hm W)

abbrev phiR := phi (sF F m) (GT hT F m hm W) (YT hT F m hm W)

theorem remWL_term_phi (p : {p : TIdx F m q × Pt ℤ // (DR hT F m hm W p.1).Nonempty}) :
    (remWL hT hE F m hm W).term (phiR hT F m hm W p) = F.remTerm m hm q W ((remEquiv F m q).symm p.1) := by
  rw [remTerm_eq_rT]
  exact wlTerm_phi rfl p

theorem remWL_term_not {t : Pt ℤ × Finset (Link ℤ)}
    (h : ¬ ∃ τ, (DR hT F m hm W τ).Nonempty ∧ label (DR hT F m hm W) τ = t.2) :
    (remWL hT hE F m hm W).term t = 0 :=
  wlTerm_not h

/-- **The derivatives of `remWL` are the sums of the termwise derivatives of `𝓡_m`.** -/
theorem remWL_deriv {j : ℕ} (hj : j ≠ 0) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    (remWL hT hE F m hm W).deriv A es Xs = ∑' i, dirDeriv (F.remTerm m hm q W i) A es Xs := by
  have h := tsum_wlTerm (GT_dep hT F m hm W) (β := F.βs m) (rfl : sF F m = _)
    (fun r => dirDeriv r A es Xs) fun r hr => dirDeriv_of_dependsOn_empty hr hj A es Xs
  refine h.trans ?_
  rw [← (remEquiv F m q).symm.tsum_eq (fun i => dirDeriv (F.remTerm m hm q W i) A es Xs)]
  exact tsum_congr fun p => by rw [remTerm_eq_rT]

end RemWL

end YMFlow.M2.Proofs.ContractionStep
