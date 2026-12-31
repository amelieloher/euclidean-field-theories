module

public import YMFlow.M2.Proofs.Remainder.EvAll
import YMFlow.Lib.OneStep.OneStep05

/-!
# The three (e.everyfield) clauses of x.remainder

`EveryFieldSbar` is `sbar_everyFam`; `EveryFieldLocal` is `loc_everyFam` with `κ = β^{1-h}`,
`s = β^{-1/2}` (`|κ| s^{j+1} ≤ β`); `EveryFieldRem` combines the three blocks of `Flow.remTerm` with the
rate `min(c/2, c'/2)`. If `c' ≤ 0` there is no local action (`c_pos`), and the clauses are vacuous.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem kappa_le {β : ℝ} (hβ : 3 ≤ β) (h j : ℕ) :
    |β ^ ((1 : ℝ) - h)| * (β ^ (-(1 : ℝ) / 2)) ^ (j + 1) ≤ 1 * β := by
  have hβ1 : (1 : ℝ) ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  rw [abs_of_pos (Real.rpow_pos_of_pos hβ0 _), one_mul]
  have h1 : β ^ ((1 : ℝ) - h) ≤ β := by
    calc β ^ ((1 : ℝ) - h) ≤ β ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by have := Nat.cast_nonneg (α := ℝ) h; linarith)
      _ = β := Real.rpow_one β
  have h2 : (β ^ (-(1 : ℝ) / 2)) ^ (j + 1) ≤ 1 :=
    pow_le_one₀ (Real.rpow_pos_of_pos hβ0 _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num))
  calc β ^ ((1 : ℝ) - h) * (β ^ (-(1 : ℝ) / 2)) ^ (j + 1) ≤ β * 1 :=
        mul_le_mul h1 h2 (by positivity) hβ0.le
    _ = β := mul_one β

theorem everyFieldSbar (hE : Facts.Calc.ExpBoundsStmt N) (hS : Facts.SU.Stmt N) :
    M2.Remainder.EveryFieldSbar N ε K := by
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  refine ⟨K.c / 2, Cw K Cm + Ce K Cm, by linarith [K.c_pos], ?_,
    fun F m hm s hs0 hs => sbar_everyFam hS hC F m hm s hs0 hs⟩
  have := Ce_nonneg K Cm
  have : (1 : ℝ) ≤ Cw K Cm := le_max_left _ _
  linarith

theorem everyFieldLocal (hE : Facts.Calc.ExpBoundsStmt N) (hS : Facts.SU.Stmt N) :
    M2.Remainder.EveryFieldLocal N ε K := by
  intro q c' Cj'
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  by_cases hc : 0 < c'
  · refine ⟨c' / 2, max 1 (1 * Lib.OneStep.CWtot c' Cm Cj'), by linarith,
      lt_of_lt_of_le one_pos (le_max_left _ _), fun β hβ h _ W => ?_⟩
    have hβ0 : 0 < β := by linarith
    have hs1 : β ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    exact loc_everyFam hS hC W.toLocalTerms (β ^ ((1 : ℝ) - h)) (β ^ (-(1 : ℝ) / 2)) β 1 hβ
      (Real.rpow_pos_of_pos hβ0 _) (by linarith) fun j _ => kappa_le hβ h j
  · exact ⟨1, 1, one_pos, one_pos, fun _ _ _ _ W => absurd W.c_pos hc⟩

theorem everyFieldRem (hE : Facts.Calc.ExpBoundsStmt N) (hS : Facts.SU.Stmt N) :
    M2.Remainder.EveryFieldRem N ε K := by
  intro q c' Cj'
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  by_cases hc : 0 < c'
  · set c := min (K.c / 2) (c' / 2) with hcdef
    set Cl := max 1 (1 * Lib.OneStep.CWtot c' Cm Cj') with hCl
    have hCl0 : 0 ≤ Cl := le_trans zero_le_one (le_max_left _ _)
    have hCw := Cw_nonneg K Cm
    have hCe := Ce_nonneg K Cm
    have hsum : 0 ≤ ∑ _k : Fin (q + 1), Cl := Finset.sum_nonneg fun _ _ => hCl0
    refine ⟨c, Cw K Cm + (Ce K Cm + ∑ _k : Fin (q + 1), Cl),
      lt_min (by linarith [K.c_pos]) (by linarith), ?_, fun F m hm W => ?_⟩
    · have : (1 : ℝ) ≤ Cw K Cm := le_max_left _ _
      linarith
    have hβ := (F.adm m hm).three_le
    have hβ1 : (1 : ℝ) ≤ F.βs m := by linarith
    have hs0 : 0 < F.βs m ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have hs1 : F.βs m ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
    have h1 : M2.EveryFieldFam c (Cw K Cm) (F.βs m)
        (fun t => F.remTerm m hm q W (Sum.inl t)) := by
      rw [rem_inl]
      exact everyFieldFam_mono (wt_everyFam hS hC F m hm _ hs0 (by linarith)) hβ1 hCw le_rfl
        (min_le_left _ _)
    have h2 : M2.EveryFieldFam c (Ce K Cm) (F.βs m)
        (fun i => F.remTerm m hm q W (Sum.inr (Sum.inl i))) := by
      rw [rem_inr_inl]
      exact everyFieldFam_mono (e_everyFam hS hC F m hm _ hs0 (by linarith)) hβ1 hCe le_rfl
        (min_le_left _ _)
    have h3 : M2.EveryFieldFam c (∑ _k : Fin (q + 1), Cl) (F.βs m)
        (fun p => F.remTerm m hm q W (Sum.inr (Sum.inr p))) := by
      refine everyFieldFam_finSum (fun _ => Cl)
        (r := fun p => F.remTerm m hm q W (Sum.inr (Sum.inr p))) (fun k => ?_) hβ1 fun _ => hCl0
      rw [rem_inr_inr]
      refine everyFieldFam_mono (loc_everyFam hS hC (W k).toLocalTerms _ _ (F.βs m) 1 hβ hs0
        (by linarith) fun j _ => ?_) hβ1 hCl0 le_rfl (min_le_right _ _)
      rw [abs_neg]
      exact kappa_le hβ k j
    exact everyFieldFam_sum (r := F.remTerm m hm q W) h1
      (everyFieldFam_sum (r := fun b => F.remTerm m hm q W (Sum.inr b)) h2 h3 hβ1 hCe hsum) hβ1
      hCw (by linarith)
  · exact ⟨1, 1, one_pos, one_pos, fun _ _ _ W => absurd (W 0).c_pos hc⟩

end YMFlow.M2.Proofs.Remainder
