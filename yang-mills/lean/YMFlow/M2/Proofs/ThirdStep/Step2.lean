module

public import YMFlow.M2.Proofs.ThirdStep.Orders
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc26
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Series.Series03

/-!
# l.thirdstep, Step 2 (10:164-169): `Ξ_{m+1}(B)` is of order `u + 1/2` for `|B| ≤ (log β_m)^D`

`Ξ_{m+1}(B) = ϑ³D³𝒳(ϑB) + ϑ³J^*(E[D³𝓡_m(ϑJB+Z)] - E[D³𝓡_m(JB+Z)]) + (ϑ³-1)J^*E[D³𝓡_m(JB+Z)]`
(`xi_eq`). The first term by t.contraction (iii) (`|ϑB| ≤ (log β_m)^{D₃}`), the second by x.pullback and
l.smoothing (`|ϑJB - JB| ≤ (ϑ-1)C(log β_m)^D`, `ϑ - 1 ≤ C/β_m`), the third by x.pullback and
l.localisation (iii) (`ϑ³ - 1 ≤ C/β_m`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The three real terms of Step 2 against `P = β^{-(u+1/2)+ε₁}`. -/
private theorem arith2 {β u ε₁ t Kb C3' CP CL kk SJ CLg CW CM : ℝ} (hβ : 1 ≤ β) (hε₁ : 0 < ε₁)
    (ht1 : 1 ≤ t) (htK : t ≤ Kb) (ht3 : t ^ 3 - 1 ≤ 3 * Kb ^ 2 * kk / β) (hC3' : 0 ≤ C3')
    (hCP : 0 ≤ CP) (hCL : 0 ≤ CL) (hkk : 0 ≤ kk) (hSJ : 0 ≤ SJ) (hCLg : 0 ≤ CLg) (hCW : 0 ≤ CW)
    (hCM : 0 ≤ CM) :
    t ^ 3 * (C3' * β ^ (-(u + 1 / 2) + ε₁)) +
        t ^ 3 * (CP * (CL * β ^ (-u + ε₁ / 2) * (kk / β * SJ * (CLg * β ^ (ε₁ / 2))) +
          CW * β ^ (-(u + 1 / 2)))) +
        (t ^ 3 - 1) * (CP * (CM * β ^ (-u + ε₁ / 2))) ≤
      (Kb ^ 3 * C3' + Kb ^ 3 * CP * (CL * (kk * SJ * CLg) + CW) + 3 * Kb ^ 2 * kk * CP * CM) *
        β ^ (-(u + 1 / 2) + ε₁) := by
  have hβ0 : 0 < β := by linarith
  set P := β ^ (-(u + 1 / 2) + ε₁)
  have hP : 0 ≤ P := Real.rpow_nonneg hβ0.le _
  have hinv : β⁻¹ = β ^ (-1 : ℝ) := (Real.rpow_neg_one β).symm
  have hp1 : β ^ (-u + ε₁ / 2) * β⁻¹ * β ^ (ε₁ / 2) ≤ P := by
    rw [hinv]
    calc β ^ (-u + ε₁ / 2) * β ^ (-1 : ℝ) * β ^ (ε₁ / 2)
        ≤ β ^ (-u + ε₁ / 2 + -1) * β ^ (ε₁ / 2) :=
          mul_le_mul_of_nonneg_right (rpow_mul_le hβ le_rfl) (Real.rpow_nonneg hβ0.le _)
      _ ≤ P := rpow_mul_le hβ (by linarith)
  have hp2 : β ^ (-(u + 1 / 2)) ≤ P := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hp3 : β⁻¹ * β ^ (-u + ε₁ / 2) ≤ P := by
    rw [hinv]; exact rpow_mul_le hβ (by linarith)
  have ht0 : 0 ≤ t := by linarith
  have hKb : 0 ≤ Kb := by linarith
  have ht3K : t ^ 3 ≤ Kb ^ 3 := pow_le_pow_left₀ ht0 htK 3
  have hT1 : t ^ 3 * (C3' * P) ≤ Kb ^ 3 * C3' * P := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ht3K (by positivity)
  have hin : CL * β ^ (-u + ε₁ / 2) * (kk / β * SJ * (CLg * β ^ (ε₁ / 2))) + CW * β ^ (-(u + 1 / 2)) ≤
      (CL * (kk * SJ * CLg) + CW) * P := by
    have e1 : CL * β ^ (-u + ε₁ / 2) * (kk / β * SJ * (CLg * β ^ (ε₁ / 2))) =
        CL * (kk * SJ * CLg) * (β ^ (-u + ε₁ / 2) * β⁻¹ * β ^ (ε₁ / 2)) := by
      rw [div_eq_mul_inv]; ring
    rw [e1, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity))
      (mul_le_mul_of_nonneg_left hp2 hCW)
  have hT2 : t ^ 3 * (CP * (CL * β ^ (-u + ε₁ / 2) * (kk / β * SJ * (CLg * β ^ (ε₁ / 2))) +
      CW * β ^ (-(u + 1 / 2)))) ≤ Kb ^ 3 * CP * (CL * (kk * SJ * CLg) + CW) * P := by
    calc _ ≤ Kb ^ 3 * (CP * ((CL * (kk * SJ * CLg) + CW) * P)) :=
          mul_le_mul ht3K (mul_le_mul_of_nonneg_left hin hCP) (by positivity) (by positivity)
      _ = _ := by ring
  have hT3 : (t ^ 3 - 1) * (CP * (CM * β ^ (-u + ε₁ / 2))) ≤ 3 * Kb ^ 2 * kk * CP * CM * P := by
    have h0 : 0 ≤ t ^ 3 - 1 := by nlinarith [one_le_pow₀ ht1 (n := 3)]
    calc (t ^ 3 - 1) * (CP * (CM * β ^ (-u + ε₁ / 2)))
        ≤ 3 * Kb ^ 2 * kk / β * (CP * (CM * β ^ (-u + ε₁ / 2))) :=
          mul_le_mul_of_nonneg_right ht3 (by positivity)
      _ = 3 * Kb ^ 2 * kk * CP * CM * (β⁻¹ * β ^ (-u + ε₁ / 2)) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp3 (by positivity)
  have hsum := add_le_add (add_le_add hT1 hT2) hT3
  calc _ ≤ Kb ^ 3 * C3' * P + Kb ^ 3 * CP * (CL * (kk * SJ * CLg) + CW) * P +
        3 * Kb ^ 2 * kk * CP * CM * P := hsum
    _ = _ := by ring

/-- **Step 2**: for `|B| ≤ (log β_m)^D`, `‖Ξ_{m+1}(B)‖_{e,D}` is of order `u + 1/2`. -/
theorem step2 (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hsm : _root_.YMFlow.M2.Smoothing.Stmt N ε K) (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K) {CF : ℝ} (hset : Lib.Misc.Setup K CF)
    (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ C : ℝ, ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M,
      ∀ (e : Link ℤ) (B : Field ℤ (Lie N)), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
        coefRowNorm (l' := 2) (XiDeriv K.params m (Dt.R m) (Dt.R (m + 1)) B) e D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  by_cases hu : 0 ≤ u
  swap
  · exact ⟨0, fun Dt => absurd Dt.hyp.u_nonneg hu⟩
  obtain ⟨c, CU, hc, hCU, hJ, hJ0⟩ := Lib.Resolvent.unif hU
  set SJ := (Lib.Series.bigB c CU 0).toReal with hSJdef
  have hSJ : 0 ≤ SJ := ENNReal.toReal_nonneg
  have hSC : Lib.Series.bigB c CU 0 ≠ ⊤ := Lib.Series.bigB_ne_top hc _ _
  have hcol : ∀ m e, ∑' f, ENNReal.ofReal |Jseq K.params m f e| ≤ Lib.Series.bigB c CU 0 :=
    fun m e => Lib.Resolvent.col_sum_le (hJ m) hc hCU.le e
  obtain ⟨D₃, hD₃, hD₃'⟩ := Lib.Misc.absorb (Lib.Laplace.Kβ K) D
  obtain ⟨CP, hCP0, hCP⟩ := Lib.Misc.pull_le_sup hP (D := D) (by linarith) hc hCU.le hJ hJ0
  obtain ⟨CL, hCL0, hCLw⟩ := gauss_lip hsm u cdec Cdec C2 C3 hD (ε₁ := ε₁ / 2) (by positivity)
    (Lib.Laplace.Kβ K * SJ)
  obtain ⟨CW, hCW0, hCW⟩ := hCLw (u + 1 / 2) (by linarith)
  obtain ⟨CM, hCM0, hCM⟩ := gauss_order hloc hset u cdec Cdec C2 C3 hD (ε₁ := ε₁ / 2)
    (by positivity) SJ
  obtain ⟨CLg, hCLg0, hCLg⟩ := Lib.Misc.log_rpow_le (D := D) (ε := ε₁ / 2) (by linarith) (by positivity)
  have hK1 := Lib.Laplace.one_le_Kβ (K := K)
  have hkk : 0 ≤ Lib.Laplace.kb_ThirdStep K * Lib.Laplace.Kβ K := mul_nonneg Lib.Laplace.kb_nonneg (by linarith)
  refine ⟨Lib.Laplace.Kβ K ^ 3 * max (C3 D₃ ε₁) 0 + Lib.Laplace.Kβ K ^ 3 * CP * (CL * (Lib.Laplace.kb_ThirdStep K * Lib.Laplace.Kβ K * SJ * CLg) + CW) +
    3 * Lib.Laplace.Kβ K ^ 2 * (Lib.Laplace.kb_ThirdStep K * Lib.Laplace.Kβ K) * CP * CM, fun Dt m hm e B hB => ?_⟩
  obtain ⟨ht1, htK, hinv, hinv3, ht_sub, ht3_sub⟩ := Lib.Laplace.theta_facts Dt hm
  obtain ⟨Ω₀, _, P, Z, hPr, hZ, -⟩ := hset m
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ1 : (1 : ℝ) ≤ Dt.βs m := by linarith
  have hβ0 : (0 : ℝ) < Dt.βs m := by linarith
  have hL := Lib.Gaussian.one_le_log hβ3
  have hJB : ∀ g, ‖(Jseq K.params m).act B g‖ ≤ SJ * Real.log (Dt.βs m) ^ D :=
    Lib.Resolvent.norm_act_le (hJ m) one_le_b hc hCU.le hB
  have hxi := xi_eq K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1)) hZ (Dt.hyp.decay m hm.le) hSC
    (hcol m) hinv hinv3 B
  set t := Lib.Laplace.theta Dt m
  -- the first term: t.contraction (iii)
  have h1 : coefRowNorm (l' := 2) (fun es Xs =>
      onestepDeriv K.params m (Dt.lam m) (Dt.R m) (Dt.R (m + 1)) (t • B) es Xs) e D ≤
        ENNReal.ofReal (max (C3 D₃ ε₁) 0 * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
    have htB : ∀ f, ‖(t • B) f‖ ≤ Real.log (Dt.βs m) ^ D₃ := fun f => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by linarith)]
      calc t * ‖B f‖ ≤ Lib.Laplace.Kβ K * Real.log (Dt.βs m) ^ D :=
            mul_le_mul htK (hB f) (norm_nonneg _) (by linarith)
        _ ≤ _ := hD₃' _ hβ3
    refine (Lib.Misc.coefRowNorm_mono _ e hD₃).trans ((row_le_onestepNorm _ _ _ _ _ _ htB e).trans ?_)
    refine (Dt.hyp.onestep D₃ (hD.trans hD₃) ε₁ hε₁ m hm).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)
  -- the second term: x.pullback and l.smoothing
  have h2 : coefRowNorm (l' := 2) (Lib.OneStep.pullC (Jseq K.params m) (fun es' Xs' =>
      (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK (t • (Jseq K.params m).act B) es' Xs' -
        (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK ((Jseq K.params m).act B) es' Xs')) e D ≤
      ENNReal.ofReal (CP * (CL * Dt.βs m ^ (-u + ε₁ / 2) *
        (Lib.Laplace.kb_ThirdStep K * Lib.Laplace.Kβ K / Dt.βs m * SJ * (CLg * Dt.βs m ^ (ε₁ / 2))) + CW * Dt.βs m ^ (-(u + 1 / 2)))) := by
    refine (hCP m _ e).trans ?_
    rw [ENNReal.ofReal_mul hCP0]
    refine mul_le_mul_right (iSup_le fun f => ?_) _
    have hT : ∀ g, inTree K.b g → (t • (Jseq K.params m).act B) g = (Jseq K.params m).act B g :=
      fun g hg => by
        rw [Pi.smul_apply, Lib.Resolvent.act_jseq_tree K.params m B (f := g) hg, smul_zero]
    have hA2 : ∀ g, ‖(Jseq K.params m).act B g‖ ≤ Lib.Laplace.Kβ K * SJ * Real.log (Dt.βs m) ^ D := fun g =>
      (hJB g).trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hK1)
    have hA1 : ∀ g, ‖(t • (Jseq K.params m).act B) g‖ ≤ Lib.Laplace.Kβ K * SJ * Real.log (Dt.βs m) ^ D :=
      fun g => by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by linarith), mul_assoc]
        exact mul_le_mul htK (hJB g) (norm_nonneg _) (by linarith)
    refine (hCW Dt m hm f _ _ hT hA1 hA2).trans ?_
    have hfs : fieldSup (t • (Jseq K.params m).act B - (Jseq K.params m).act B)
        (nearLinks (Dt.βs m) f) ≤
          ENNReal.ofReal (Lib.Laplace.kb_ThirdStep K * Lib.Laplace.Kβ K / Dt.βs m * SJ * (CLg * Dt.βs m ^ (ε₁ / 2))) := by
      refine fieldSup_le_ofReal _ fun g => ?_
      have hsm' : (t • (Jseq K.params m).act B - (Jseq K.params m).act B) g =
          (t - 1) • (Jseq K.params m).act B g := by
        rw [Pi.sub_apply, Pi.smul_apply, sub_smul, one_smul]
      rw [hsm', norm_smul, Real.norm_of_nonneg (by linarith), mul_assoc]
      refine mul_le_mul ht_sub ((hJB g).trans (mul_le_mul_of_nonneg_left (hCLg _ hβ1) hSJ))
        (norm_nonneg _) (by positivity)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := CL * Dt.βs m ^ (-u + ε₁ / 2)) (by positivity)]
    exact add_le_add (mul_le_mul_right hfs _) le_rfl
  -- the third term: x.pullback and l.localisation (iii)
  have h3 : coefRowNorm (l' := 2) (Lib.OneStep.pullC (Jseq K.params m) (fun es' Xs' =>
      (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK ((Jseq K.params m).act B) es' Xs')) e D ≤
        ENNReal.ofReal (CP * (CM * Dt.βs m ^ (-u + ε₁ / 2))) := by
    refine (hCP m _ e).trans ?_
    rw [ENNReal.ofReal_mul hCP0]
    exact mul_le_mul_right (iSup_le fun f => hCM Dt m hm f _ hJB) _
  have ht3 : 0 ≤ t ^ 3 - 1 := by nlinarith [one_le_pow₀ ht1 (n := 3)]
  have hcomb := Lib.Gaussian.coefRowNorm_le_add3 (d := XiDeriv K.params m (Dt.R m) (Dt.R (m + 1)) B)
    (a1 := ENNReal.ofReal (t ^ 3)) (a2 := ENNReal.ofReal (t ^ 3)) (a3 := ENNReal.ofReal (t ^ 3 - 1))
    e D fun es as => by
      rw [hxi]
      refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [enorm_mul, Real.enorm_of_nonneg (by positivity)]
      · rw [enorm_mul, Real.enorm_of_nonneg (by positivity)]
      · rw [enorm_mul, Real.enorm_of_nonneg ht3]
  refine hcomb.trans ?_
  calc _ ≤ ENNReal.ofReal (t ^ 3) * ENNReal.ofReal (max (C3 D₃ ε₁) 0 * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) +
        ENNReal.ofReal (t ^ 3) * ENNReal.ofReal (CP * (CL * Dt.βs m ^ (-u + ε₁ / 2) *
          (Lib.Laplace.kb_ThirdStep K * Lib.Laplace.Kβ K / Dt.βs m * SJ * (CLg * Dt.βs m ^ (ε₁ / 2))) + CW * Dt.βs m ^ (-(u + 1 / 2)))) +
        ENNReal.ofReal (t ^ 3 - 1) * ENNReal.ofReal (CP * (CM * Dt.βs m ^ (-u + ε₁ / 2))) :=
        add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)) (mul_le_mul_right h3 _)
    _ = ENNReal.ofReal (t ^ 3 * (max (C3 D₃ ε₁) 0 * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) +
        t ^ 3 * (CP * (CL * Dt.βs m ^ (-u + ε₁ / 2) *
          (Lib.Laplace.kb_ThirdStep K * Lib.Laplace.Kβ K / Dt.βs m * SJ * (CLg * Dt.βs m ^ (ε₁ / 2))) + CW * Dt.βs m ^ (-(u + 1 / 2)))) +
        (t ^ 3 - 1) * (CP * (CM * Dt.βs m ^ (-u + ε₁ / 2)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul ht3, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (arith2 hβ1 hε₁ ht1 htK ht3_sub (le_max_right _ _) hCP0 hCL0 hkk hSJ hCLg0 hCW0 hCM0)

end YMFlow.M2.Proofs.ThirdStep
