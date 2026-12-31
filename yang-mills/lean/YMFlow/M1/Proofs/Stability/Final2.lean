module

public import YMFlow.M1.Proofs.Stability.Final
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus08

/-!
# Stability: the first two clauses of the body
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open YMFlow.Stability (epsI accum Body)
open scoped ENNReal

theorem clause1 (hL : Legendre.Stmt) (hLap : Facts.LaplacianStmt) {p : BlockParams}
    {η ν c0 ν0 θ μ CS : ℝ} {m0 : ℕ} {Kt : ℕ → Kern} (hD : CoreData p η ν c0 ν0 θ μ m0 Kt)
    (hη : 0 < η) (hν : 0 < ν) (hc0 : 0 < c0) (hν0 : 0 < ν0) (hθ : 0 < θ) (hμ : 0 < μ)
    (hCS : 0 < CS) (hC : ∀ j, Symbols.Conj p.b p.r j CS) {C : ℝ} (hCB : Bconst η ν c0 ν0 θ CS ≤ C)
    (hCpos : 0 < C) {m : ℕ} (hm : m ≤ m0) (k : Dir → ℝ) :
    ENNReal.ofReal (mnorm ((Kt m).symbolK k - (Kseq p m).symbolK k)) ≤
      ENNReal.ofReal (C * kEuc k ^ 4) * accum p Kt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [hD.h0, sub_self, mnorm_zero']
    simp
  have hX := hD.cls m hm1 hm
  have hY := hD.clsS m
  have hzero : ∀ k : Dir → ℝ, k = 0 → (Kt m).symbolK k - (Kseq p m).symbolK k = 0 := by
    intro k hk
    subst hk
    rw [symbolK_zero hL hX hη hν.le, symbolK_zero hL hY hc0 hν0.le, sub_zero]
  by_cases hacc : accum p Kt m = ⊤
  · by_cases hk0 : k = 0
    · rw [hzero k hk0, mnorm_zero']; simp
    · rw [hacc, ENNReal.mul_top]
      · exact le_top
      · have := Lib.Misc.kEuc_pos hk0
        simpa using (by positivity : 0 < C * kEuc k ^ 4)
  · obtain ⟨k', hk', habs, hper⟩ := Lib.Torus.reduce_kbox k
    rw [← Lib.Torus.symbolK_period (Kt m) k k' hper, ← Lib.Torus.symbolK_period (Kseq p m) k k' hper]
    have h1 := symDiff_kbox_le hL hLap hD hη hν hc0 hν0 hθ hμ hCS hC hm hm1 hacc hk'
    have h2 : kEuc k' ^ 4 ≤ kEuc k ^ 4 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Lib.Torus.kEuc_le_of_abs_le habs) 4
    have h3 : 0 ≤ (accum p Kt m).toReal := ENNReal.toReal_nonneg
    have hB0 := Bconst_nonneg hη hν hc0 hν0 hθ hCS
    have h4 : mnorm ((Kt m).symbolK k' - (Kseq p m).symbolK k') ≤ C * kEuc k ^ 4 * (accum p Kt m).toReal :=
      h1.trans (by
        have : Bconst η ν c0 ν0 θ CS * kEuc k' ^ 4 ≤ C * kEuc k ^ 4 :=
          mul_le_mul hCB h2 (by positivity) hCpos.le
        exact mul_le_mul_of_nonneg_right this h3)
    calc ENNReal.ofReal (mnorm ((Kt m).symbolK k' - (Kseq p m).symbolK k'))
        ≤ ENNReal.ofReal (C * kEuc k ^ 4 * (accum p Kt m).toReal) := ENNReal.ofReal_le_ofReal h4
      _ = ENNReal.ofReal (C * kEuc k ^ 4) * accum p Kt m := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hacc]

theorem clause2 (hL : Legendre.Stmt) (hLap : Facts.LaplacianStmt) (hL1 : Facts.Fourier.L1Stmt)
    {p : BlockParams} {η ν c0 ν0 θ μ CS C0 : ℝ} {m0 : ℕ} {Kt : ℕ → Kern}
    (hD : CoreData p η ν c0 ν0 θ μ m0 Kt)
    (hη : 0 < η) (hν : 0 < ν) (hc0 : 0 < c0) (hν0 : 0 < ν0) (hθ : 0 < θ) (hμ : 0 < μ)
    (hCS : 0 < CS) (hC : ∀ j, Symbols.Conj p.b p.r j CS)
    (hKb : ∀ m (e e' : Link ℤ), |Kseq p m e e'| ≤ C0 * Real.exp (-(3 * ν0 * (ldist e e' : ℝ))))
    {C c : ℝ} (hCB : Bconst η ν c0 ν0 θ CS * (2 * Real.pi) ^ 4 ≤ C) (hCK : η⁻¹ + C0 ≤ C)
    (hcν : c ≤ ν) (hcν0 : c ≤ 3 * ν0) (hCpos : 0 < C) {m : ℕ} (hm : m ≤ m0) (e e' : Link ℤ) :
    ENNReal.ofReal |Kt m e e' - Kseq p m e e'| ≤
      ENNReal.ofReal C * min (accum p Kt m) (ENNReal.ofReal (Real.exp (-(c * (ldist e e' : ℝ))))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [hD.h0, sub_self, abs_zero]
    simp
  have hX := hD.cls m hm1 hm
  have hY := hD.clsS m
  have hd : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
  have hC0 : 0 ≤ C0 := by
    have := (abs_nonneg (Kseq p 0 e e')).trans (hKb 0 e e')
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  -- the exponential bound
  have hexp : |Kt m e e' - Kseq p m e e'| ≤ C * Real.exp (-(c * (ldist e e' : ℝ))) := by
    have h1 := cls_entry_le hX hη e e'
    have h2 := hKb m e e'
    have e1 : |Kt m e e'| ≤ η⁻¹ * Real.exp (-(c * (ldist e e' : ℝ))) := by
      have : |Kt m e e'| ≤ η⁻¹ * Real.exp (-(ν * (ldist e e' : ℝ))) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        exact h1
      refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
    have e2 : |Kseq p m e e'| ≤ C0 * Real.exp (-(c * (ldist e e' : ℝ))) :=
      h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC0)
    calc |Kt m e e' - Kseq p m e e'| ≤ |Kt m e e'| + |Kseq p m e e'| := abs_sub _ _
      _ ≤ (η⁻¹ + C0) * Real.exp (-(c * (ldist e e' : ℝ))) := by linarith
      _ ≤ C * Real.exp (-(c * (ldist e e' : ℝ))) :=
          mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le
  have hE : ENNReal.ofReal |Kt m e e' - Kseq p m e e'| ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c * (ldist e e' : ℝ)))) := by
    rw [← ENNReal.ofReal_mul hCpos.le]
    exact ENNReal.ofReal_le_ofReal hexp
  by_cases hacc : accum p Kt m = ⊤
  · rw [hacc, min_eq_right le_top]
    exact hE
  · have hB0 := Bconst_nonneg hη hν hc0 hν0 hθ hCS
    have hsX := fun i i' => (summable_row_abs hX hη hν.le i i').1
    have hsY := fun i i' => (summable_row_abs hY hc0 hν0.le i i').1
    have hsF : ∀ i i' : Dir, Summable fun z : Pt ℤ => |((Kt m) - (Kseq p m)) (0, i) (z, i')| := by
      intro i i'
      refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_) ((hsX i i').add (hsY i i'))
      simp only [Pi.sub_apply]
      exact abs_sub _ _
    have hFt : ((Kt m) - (Kseq p m)).TransInv := fun v e e' => by
      simp only [Pi.sub_apply]
      rw [hX.transInv v e e', hY.transInv v e e']
    have hbound := kernel_le_of_symbol hL1 ((Kt m) - (Kseq p m)) hFt hsF
      (Bconst η ν c0 ν0 θ CS * (2 * Real.pi) ^ 4 * (accum p Kt m).toReal) (fun k hk => by
        rw [Lib.Torus.symbolK_sub _ _ hsX hsY]
        refine (symDiff_kbox_le hL hLap hD hη hν hc0 hν0 hθ hμ hCS hC hm hm1 hacc hk).trans ?_
        have h4 : kEuc k ^ 4 ≤ (2 * Real.pi) ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Lib.Misc.kEuc_le hk) 4
        have h3 : 0 ≤ (accum p Kt m).toReal := ENNReal.toReal_nonneg
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hB0) h3) e e'
    simp only [Pi.sub_apply] at hbound
    have hA : ENNReal.ofReal |Kt m e e' - Kseq p m e e'| ≤ ENNReal.ofReal C * accum p Kt m := by
      calc ENNReal.ofReal |Kt m e e' - Kseq p m e e'|
          ≤ ENNReal.ofReal (C * (accum p Kt m).toReal) := by
            refine ENNReal.ofReal_le_ofReal (hbound.trans ?_)
            have h3 : 0 ≤ (accum p Kt m).toReal := ENNReal.toReal_nonneg
            exact mul_le_mul_of_nonneg_right hCB h3
        _ = _ := by rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_toReal hacc]
    rcases le_total (accum p Kt m) (ENNReal.ofReal (Real.exp (-(c * (ldist e e' : ℝ))))) with h | h
    · rw [min_eq_left h]; exact hA
    · rw [min_eq_right h]; exact hE

end YMFlow.M1.Stability
