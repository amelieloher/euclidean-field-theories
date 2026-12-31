module

public import YMFlow.M2.Proofs.ThirdStep.Step3
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Series.Series07

/-!
# l.thirdstep (i), second claim: `Order`

`‖Ξ_{m+1}(B)‖_{e,D} ≤ ‖Ξ_{m+1}(B')‖_{e,D} + ‖D³𝓡_{m+1}(B) - D³𝓡_{m+1}(B')‖_{e,D}
+ ‖J^*(E[D³𝓡_m(JB+Z)] - E[D³𝓡_m(JB'+Z)])‖_{e,D}` (`xi_split`): Step 2 at `B'` (with `D₂ ≥ 6D`),
l.localisation (`Local`) and the estimate `pull_diff` below.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- (e.pullback) with the split of `f` at `|f - be| = L⁴` (10:175-179): the pulled back difference of
the expectations is of every order. -/
theorem pull_diff (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hsm : _root_.YMFlow.M2.Smoothing.Stmt N ε K) (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K) {CF : ℝ} (hset : Lib.Misc.Setup K CF)
    (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M,
      ∀ (e : Link ℤ) (B : Field ℤ (Lie N)),
        (∀ h, ‖B h‖ ≤ Real.log (Dt.βs m) ^ D * (1 + (ldist e h : ℝ)) ^ D) →
        coefRowNorm (l' := 2) (Lib.OneStep.pullC (Jseq K.params m) (fun es Xs =>
          (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK ((Jseq K.params m).act B) es Xs -
            (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK
              ((Jseq K.params m).act (cut B e (Real.log (Dt.βs m) ^ 5))) es Xs)) e D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2))) := by
  obtain ⟨c, CU, hc, hCU, hJ, hJ0⟩ := Lib.Resolvent.unif hU
  obtain ⟨CP, hCP, hpull⟩ := Lib.Misc.pull_le hP (D := D) (by linarith) hJ0
  obtain ⟨Cg, hCg0, hCg⟩ := gauss_bound hloc hset u cdec Cdec C2 C3 hD
  obtain ⟨CS, hCSw⟩ := hsm.2.1 u cdec Cdec C2 C3 D hD
  obtain ⟨Cw, hCw⟩ := hCSw (u + 1 / 2) (by linarith)
  have hB1 : 0 ≤ (Lib.Series.bigB (c / 2) CU D).toReal := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ (Lib.Series.bigB c CU D).toReal := ENNReal.toReal_nonneg
  refine ⟨CP * (2 * Cg * Real.exp ((Cg + (u + 1 / 2)) ^ 2 / (4 * (c / 2))) * (Lib.Series.bigB (c / 2) CU D).toReal +
    (max CS 0 * Real.exp ((max CS 0 + D + (u + 1 / 2)) ^ 2 / (4 * (c / 2))) *
      (Lib.Series.bigB (c / 2) CU D).toReal + max Cw 0) * (Lib.Series.bigB c CU D).toReal), by positivity,
    fun Dt m hm e B hB => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ0 : (0 : ℝ) < Dt.βs m := by linarith
  have hL := Lib.Gaussian.one_le_log hβ3
  have hx := diff_row hm hc hCU.le (hJ m) hCg0 (by linarith) (hCg Dt m hm) (hCw Dt m hm) hB
  have hsum := split_sum (fun f => ENNReal.ofReal (|Jseq K.params m f e| *
    (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D)) (fun f => ENNReal.ofReal (|Jseq K.params m f e| *
    (1 + 2 * (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D)) _
    (fun f => Real.log (Dt.βs m) ^ 4 < (pdist f.1 (coarseZ K.b e.1) : ℝ))
    (fun f => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by
        linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (pdist f.1 (coarseZ K.b e.1) : ℝ))]) (by linarith))
        (abs_nonneg _))) hx
  have hfar := (Lib.Resolvent.col_tail (hJ m) hc hCU.le D (Real.log (Dt.βs m) ^ 4) e).trans_eq
    (show _ = ENNReal.ofReal (Real.exp (-(c / 2 * Real.log (Dt.βs m) ^ 4)) *
      (Lib.Series.bigB (c / 2) CU D).toReal) by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (Lib.Series.bigB_ne_top (half_pos hc) CU D)])
  have hall := (Lib.Series.col_le (D := D) hc hCU.le (hJ m) e).trans_eq
    (ENNReal.ofReal_toReal (Lib.Series.bigB_ne_top hc CU D)).symm
  have hK1 : 0 ≤ 2 * Cg * Dt.βs m ^ Cg := by positivity
  have hM : 0 ≤ Real.log (Dt.βs m) ^ D := Real.rpow_nonneg (by linarith) _
  have hK2 : 0 ≤ max CS 0 * Dt.βs m ^ max CS 0 * (Real.log (Dt.βs m) ^ D *
      (Real.exp (-(c / 2 * Real.log (Dt.βs m) ^ 5)) * (Lib.Series.bigB (c / 2) CU D).toReal)) +
        max Cw 0 * Dt.βs m ^ (-(u + 1 / 2)) := by positivity
  refine (hpull m _ e).trans ((mul_le_mul_right hsum _).trans ?_)
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right hfar _) (mul_le_mul_right hall _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (p := 2 * Cg * Dt.βs m ^ Cg) hK1, ← ENNReal.ofReal_mul hK2,
    ← ENNReal.ofReal_add (mul_nonneg hK1 (by positivity)) (mul_nonneg hK2 hB0),
    ← ENNReal.ofReal_mul hCP.le]
  refine ENNReal.ofReal_le_ofReal (arith3 (bD := Dt.βs m ^ D) hCP.le hCg0 (le_max_right _ _) hB0 hB1 (by positivity)
    (Real.exp_pos _).le (every_order' hc _ _ hβ3 (by norm_num)) ?_ ?_)
  · rw [← Real.rpow_add hβ0]
    exact every_order' hc _ _ hβ3 (by norm_num)
  · exact Real.rpow_le_rpow (Real.log_nonneg (by linarith))
      ((Real.log_le_sub_one_of_pos hβ0).trans (by linarith)) (by linarith)

/-- **l.thirdstep (i), second claim**. -/
theorem order (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hsm : _root_.YMFlow.M2.Smoothing.Stmt N ε K) (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K) {CF : ℝ} (hset : Lib.Misc.Setup K CF) :
    _root_.YMFlow.M2.ThirdStep.Order N ε K := by
  intro u cdec Cdec C2 C3 D hD ε₁ hε₁
  by_cases hu : 0 ≤ u
  swap
  · exact ⟨0, fun Dt => absurd Dt.hyp.u_nonneg hu⟩
  obtain ⟨D₂, hD₂, hD₂'⟩ := Lib.Misc.absorb (2 ^ D) (6 * D)
  obtain ⟨C1, hC1⟩ := step2 hloc hsm hP hU hset u cdec Cdec C2 C3 (D := D₂) (by linarith) hε₁
  obtain ⟨Cl, hCl0, hCl⟩ := local_term hloc u cdec Cdec C2 C3 hD (u + 1 / 2) (by linarith)
  obtain ⟨Cd, hCd0, hCd⟩ := pull_diff hloc hsm hP hU hset u cdec Cdec C2 C3 hD hu
  obtain ⟨c, CU, hc, hCU, hJ, -⟩ := Lib.Resolvent.unif hU
  refine ⟨max C1 0 + Cl + Cd, fun Dt m hm e B hB => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ1 : (1 : ℝ) ≤ Dt.βs m := by linarith
  have hL := Lib.Gaussian.one_le_log hβ3
  have hB' : ∀ h, ‖B h‖ ≤ Real.log (Dt.βs m) ^ D * (1 + (ldist e h : ℝ)) ^ D :=
    Lib.Misc.norm_le_of_weightedSup (Real.rpow_nonneg (by linarith) _) hB
  have hcut : ∀ f, ‖cut B e (Real.log (Dt.βs m) ^ 5) f‖ ≤ Real.log (Dt.βs m) ^ D₂ := fun f =>
    (cut_bound hL (by linarith) hB' f).trans (hD₂' _ hβ3)
  have h1 := (Lib.Misc.coefRowNorm_mono _ e (by linarith : D ≤ D₂)).trans (hC1 Dt m hm e _ hcut)
  obtain ⟨Ω₀, _, P, Z, hPr, hZ, -⟩ := hset m
  have hsplit := xi_split K.params m (Dt.R m) (Dt.R (m + 1)) hZ (Dt.hyp.decay m hm.le)
    (Lib.Series.bigB_ne_top hc CU 0) (fun e => Lib.Resolvent.col_sum_le (hJ m) hc hCU.le e) B
    (cut B e (Real.log (Dt.βs m) ^ 5))
  refine (Lib.Gaussian.coefRowNorm_le_add3
    (d1 := XiDeriv K.params m (Dt.R m) (Dt.R (m + 1)) (cut B e (Real.log (Dt.βs m) ^ 5)))
    (d2 := fun es Xs => (Dt.R (m + 1)).deriv B es Xs -
      (Dt.R (m + 1)).deriv (cut B e (Real.log (Dt.βs m) ^ 5)) es Xs)
    (d3 := Lib.OneStep.pullC (Jseq K.params m) (fun es Xs =>
      (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK ((Jseq K.params m).act B) es Xs -
        (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK
          ((Jseq K.params m).act (cut B e (Real.log (Dt.βs m) ^ 5))) es Xs))
    (a1 := 1) (a2 := 1) (a3 := 1) e D fun es as => ?_).trans ?_
  · rw [hsplit]
    simp only [one_mul]
    exact enorm_sub_le.trans (add_le_add (enorm_add_le _ _) le_rfl)
  simp only [one_mul]
  refine (add_le_add (add_le_add h1 (hCl Dt m hm e B)) (hCd Dt m hm e B hB')).trans ?_
  have hp : Dt.βs m ^ (-(u + 1 / 2)) ≤ Dt.βs m ^ (-(u + 1 / 2) + ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have hq : 0 ≤ Dt.βs m ^ (-(u + 1 / 2)) := Real.rpow_nonneg (by linarith) _
  have hx : 0 ≤ Dt.βs m ^ (-(u + 1 / 2) + ε₁) := Real.rpow_nonneg (by linarith) _
  have hm0 : 0 ≤ max C1 0 * Dt.βs m ^ (-(u + 1 / 2) + ε₁) := mul_nonneg (le_max_right _ _) hx
  calc _ ≤ ENNReal.ofReal (max C1 0 * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) +
        ENNReal.ofReal (Cl * Dt.βs m ^ (-(u + 1 / 2))) + ENNReal.ofReal (Cd * Dt.βs m ^ (-(u + 1 / 2))) :=
        add_le_add (add_le_add (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)) le_rfl) le_rfl
    _ = ENNReal.ofReal (max C1 0 * Dt.βs m ^ (-(u + 1 / 2) + ε₁) + Cl * Dt.βs m ^ (-(u + 1 / 2)) +
        Cd * Dt.βs m ^ (-(u + 1 / 2))) := by
        rw [ENNReal.ofReal_add (add_nonneg hm0 (mul_nonneg hCl0 hq)) (mul_nonneg hCd0 hq),
          ENNReal.ofReal_add hm0 (mul_nonneg hCl0 hq)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have := mul_le_mul_of_nonneg_left hp hCl0
        have := mul_le_mul_of_nonneg_left hp hCd0
        nlinarith)

end YMFlow.M2.Proofs.ThirdStep
