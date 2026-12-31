module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Paper.Defs.S11
public import YMFlow.Paper.Defs.S9
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Series.Series09

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.JetForm.Series`
- `YMFlow.M2.Proofs.Image.Series`
- `YMFlow.M2.Proofs.JetForm.Eval`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_iteratedFDeriv_phiT_le (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N)
    (t : Pt ℤ × Finset (Link ℤ)) (k : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ k (phiT W.toLocalTerms B t) s‖ ≤
      Mb B ^ k * (cNorm (W.a t.2) t.2 k).toReal * cnt B (shiftLinks t.1 t.2) := by
  by_cases h : ∃ e ∈ B.support, e ∈ shiftLinks t.1 t.2
  · obtain ⟨e, he, heY⟩ := h
    have hc1 : 1 ≤ cnt B (shiftLinks t.1 t.2) := by
      have := Finset.single_le_sum (f := fun e => if e ∈ shiftLinks t.1 t.2 then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) he
      simp only [heY, if_true] at this
      exact this
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_phiT]
    have h1 := (derivX (fT W.toLocalTerms t) (shiftLinks t.1 t.2)
      (expField (s • (B : Link ℤ → Lie N))) k).le_opNorm (fun _ => BY B (shiftLinks t.1 t.2))
    have h2 : ‖derivX (fT W.toLocalTerms t) (shiftLinks t.1 t.2)
        (expField (s • (B : Link ℤ → Lie N))) k‖ ≤ (cNorm (W.a t.2) t.2 k).toReal := by
      unfold fT
      rw [YMFlow.Lib.Torus.norm_derivX_shift]
      exact YMFlow.Lib.Taylor.norm_derivX_le W.toLocalTerms t.2 _ le_rfl
    have h3 : (∏ _i : Fin k, ‖BY B (shiftLinks t.1 t.2)‖) ≤ Mb B ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_BY_le B _) k
    have hn : 0 ≤ (cNorm (W.a t.2) t.2 k).toReal := ENNReal.toReal_nonneg
    calc _ ≤ _ := h1
      _ ≤ (cNorm (W.a t.2) t.2 k).toReal * Mb B ^ k :=
          mul_le_mul h2 h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hn
      _ = Mb B ^ k * (cNorm (W.a t.2) t.2 k).toReal * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (pow_nonneg (Mb_nonneg B) k) hn)
  · push Not at h
    rw [phiT_eq_zero W B t h, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (Mb_nonneg B) k) ENNReal.toReal_nonneg)
      (cnt_nonneg B _)

/-- `W(exp(sB)) - W(1)` is smooth in `s`. -/
theorem diff_contDiff (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun s : ℝ => W.diff 1 (expField (s • (B : Link ℤ → Lie N))) := by
  simp only [diff_eq_tsum]
  exact contDiff_tsum (phiT_contDiff W B) (fun k _ => summable_bound W.toLocalTerms B k)
    (fun k t x _ => norm_iteratedFDeriv_phiT_le W B t k x)

/-- The derivatives of `W(exp(sB)) - W(1)` at `0`, term by term. -/
theorem iteratedDeriv_diff (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ => W.diff 1 (expField (s • (B : Link ℤ → Lie N)))) 0 =
      ∑' t : Pt ℤ × Finset (Link ℤ), derivX (fT W.toLocalTerms t) (shiftLinks t.1 t.2) 1 m
        (fun _ => BY B (shiftLinks t.1 t.2)) := by
  simp only [diff_eq_tsum]
  rw [iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_tsum_apply (N := ⊤) (phiT_contDiff W B)
      (fun k _ => summable_bound W.toLocalTerms B k)
      (fun k t x _ => norm_iteratedFDeriv_phiT_le W B t k x) (by simp) 0]
  have hs : Summable fun t => iteratedFDeriv ℝ m (phiT W.toLocalTerms B t) 0 :=
    Summable.of_norm_bounded (summable_bound W.toLocalTerms B m)
      fun t => norm_iteratedFDeriv_phiT_le W B t m 0
  rw [ContinuousMultilinearMap.tsum_eval hs]
  refine tsum_congr fun t => ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_phiT, expField_zero_smul]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem phi_eq (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N))
    (t : Pt ℤ × Finset (Link ℤ)) (s₀ σ : ℝ) :
    phi W U A t (s₀ + σ) = chart (fT W t) (shiftLinks t.1 t.2) (expMul (s₀ • A) U)
      (σ • YMFlow.Lib.Series.BY_Image A (shiftLinks t.1 t.2)) - fT W t U := by
  unfold phi chart
  congr 1
  apply YMFlow.Lib.Torus.dependsOn_shift (W.dep t.2) t.1
  intro e he
  have he' : e ∈ shiftLinks t.1 t.2 := he
  simp only [expMul, extendZero, he', dite_true, Pi.smul_apply, YMFlow.Lib.Series.BY_Image]
  rw [YMFlow.Lib.Torus.expSU_add_smul (A e) s₀ σ, mul_assoc]

theorem phi_hasDerivAt (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N))
    (t : Pt ℤ × Finset (Link ℤ)) (s₀ : ℝ) :
    HasDerivAt (phi W U A t) (fderiv ℝ (chart (fT W t) (shiftLinks t.1 t.2) (expMul (s₀ • A) U)) 0
      (YMFlow.Lib.Series.BY_Image A (shiftLinks t.1 t.2))) s₀ := by
  set G := chart (fT W t) (shiftLinks t.1 t.2) (expMul (s₀ • A) U)
  set B := YMFlow.Lib.Series.BY_Image A (shiftLinks t.1 t.2)
  have hG : DifferentiableAt ℝ G 0 :=
    ((YMFlow.Lib.Torus.isCk_shift (W.smooth t.2) t.1) (expMul (s₀ • A) U)).differentiableAt (by simp)
  have hL : HasDerivAt (fun σ : ℝ => σ • B) B 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const B
  have hcomp : HasDerivAt (fun σ : ℝ => G (σ • B)) (fderiv ℝ G 0 B) 0 := by
    exact hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  have h2 : HasDerivAt (fun σ : ℝ => G (σ • B)) (fderiv ℝ G 0 B) (s₀ - s₀) := by
    rw [sub_self]; exact hcomp
  have h3 := (HasDerivAt.comp_sub_const s₀ s₀ h2).sub_const (fT W t U)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  have := phi_eq W U A t s₀ (x - s₀)
  rw [add_sub_cancel] at this
  rw [this]

/-- `s ↦ W(exp(sY1_e)U) - W(U)` is differentiable at `0`. -/
theorem hasDerivAt_diff (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) :
    ∃ d : ℝ, HasDerivAt (fun s : ℝ => W.diff U (expMul (s • atLink e Y) U)) d 0 := by
  have hu : Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      ‖Y‖ * (if e ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 1).toReal else 0) :=
    (summable_mem_cNorm W e 1).mul_left _
  have hg0 : Summable fun t => phi W U (atLink e Y) t 0 := by
    have : (fun t => phi W U (atLink e Y) t 0) = fun _ => 0 := by
      funext t
      have h : expMul ((0 : ℝ) • atLink e Y) U = U := by
        funext f; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
      simp only [phi, h, sub_self]
    rw [this]; exact summable_zero
  simp only [YMFlow.Lib.Series.diff_eq_tsum_Image]
  exact ⟨_, hasDerivAt_tsum hu (fun t y => phi_hasDerivAt W U _ t y)
    (fun t y => norm_deriv_phi_le W U e Y t y) hg0 0⟩

/-- The Taylor coefficients of `s ↦ W(exp(sB)) - W(1)` at `0`: `(m!)⁻¹ D^mW(1)(B, …, B)`, and `0` for
`m = 0`. -/
theorem taylorCoeff_diff (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N) (m : ℕ) (hm : 1 ≤ m) :
    taylorCoeff m (fun s : ℝ => W.diff 1 (expField (s • (B : Link ℤ → Lie N)))) =
      (m.factorial : ℝ)⁻¹ * (coverForm W.a m hm).evalFin (fun _ => B) := by
  rw [taylorCoeff, iteratedDeriv_diff, tsum_derivX_eq_evalFin W.toLocalTerms B m hm, div_eq_mul_inv,
    mul_comm]

/-- The Taylor coefficients of `s ↦ W'_h(exp(sB)) - W'_h(1)` through `actionForms`. -/
theorem taylorCoeff_action {q : ℕ} (W' : Fin (q + 1) → LocalAction N c Cj) (h : Fin (q + 1))
    (B : Link ℤ →₀ Lie N) (m : ℕ) :
    taylorCoeff m (fun s : ℝ => (W' h).diff 1 (expField (s • (B : Link ℤ → Lie N)))) =
      (m.factorial : ℝ)⁻¹ * (actionForms W' h m).evalFin (fun _ => B) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [taylorCoeff_diff_zero]
    simp [actionForms, evalFin_zero]
  · have hm' : 1 ≤ m := hm
    rw [taylorCoeff_diff (W' h) B m hm', actionForms, dif_pos hm', dif_pos h.is_lt]

end YMFlow.Lib.Series
