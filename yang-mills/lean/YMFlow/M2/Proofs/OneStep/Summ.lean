module

public import YMFlow.M2.Proofs.OneStep.Setup
public import YMFlow.M2.Statements.OneStep
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.OneStep.XM1
import YMFlow.Lib.Laplace.Laplace01
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# p.onestep, the sums of (e.onestep) are the paper's

The conclusion `OnestepOfOrder` asserts, at the fields `|B| ≤ (log β_m)^D`, that the sums of `onestepDerivZ`
converge (`OnestepSummable`). The terms of `𝓡_{m+1}` are read at `rB`, `r = (β_{m+1}/β_m)^{1/2} ≤ 1`, which
lies in a ball `|A| ≤ (log β_{m+1})^{D'}` (by (e.rough), `β_m ≤ β_{m+1} + C`), where the remainders of order `u`
are smooth and their derivatives summable (hypothesis); the rows of `J_m`, `K_{m+1}` and the Gaussian sums are
those of p.comparison (with the data `W_h = W_{m,h}`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The factor `c₁ ≥ 1` with `log β_m ≤ c₁ log β_{m+1}`. -/
noncomputable def logFactor (K : Construction N ε) : ℝ :=
  1 + Real.log (1 + 2 * (kappa N * Real.log K.b) / 3) / Real.log 3

theorem one_le_logFactor (K : Construction N ε) : 1 ≤ logFactor K := by
  have h3 : 0 < Real.log 3 := by linarith [YMFlow.Lib.Misc.one_lt_log_three]
  have hl : 0 ≤ Real.log (1 + 2 * (kappa N * Real.log K.b) / 3) :=
    Real.log_nonneg (by linarith [YMFlow.Lib.Laplace.kappa_b_nonneg (K := K)])
  unfold logFactor
  linarith [div_nonneg hl h3.le]

/-- `log β_m ≤ c₁ log β_{m+1}`. -/
theorem log_le_logFactor (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) :
    Real.log (F.βs m) ≤ logFactor K * Real.log (F.βs (m + 1)) := by
  have h3 : 3 ≤ F.βs (m + 1) := YMFlow.Lib.Misc.three_le_beta hm1
  have h3' : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hk := YMFlow.Lib.Laplace.kappa_b_nonneg (K := K)
  set C0 := 2 * (kappa N * Real.log K.b)
  have hle : F.βs m ≤ F.βs (m + 1) * (1 + C0 / 3) := by
    have := YMFlow.Lib.OneStep.beta_le_succ F hm1
    nlinarith
  have hL3 : Real.log 3 ≤ Real.log (F.βs (m + 1)) := Real.log_le_log (by norm_num) h3
  have hlog3 : 0 < Real.log 3 := by linarith [YMFlow.Lib.Misc.one_lt_log_three]
  have hl : 0 ≤ Real.log (1 + C0 / 3) := Real.log_nonneg (by linarith)
  calc Real.log (F.βs m) ≤ Real.log (F.βs (m + 1) * (1 + C0 / 3)) :=
        Real.log_le_log (by linarith) hle
    _ = Real.log (F.βs (m + 1)) + Real.log (1 + C0 / 3) :=
        Real.log_mul (by linarith) (by linarith)
    _ ≤ Real.log (F.βs (m + 1)) + Real.log (F.βs (m + 1)) * (Real.log (1 + C0 / 3) / Real.log 3) := by
        have : Real.log (1 + C0 / 3) ≤ Real.log (F.βs (m + 1)) * (Real.log (1 + C0 / 3) / Real.log 3) := by
          rw [mul_div_assoc', le_div_iff₀ hlog3]
          nlinarith
        linarith
    _ = logFactor K * Real.log (F.βs (m + 1)) := by unfold logFactor; ring

/-- The exponent `D'` of the ball at the scale `ℓ_{m+1}` which contains the rescaled ball. -/
noncomputable def expSucc (K : Construction N ε) (D : ℝ) : ℝ :=
  D + D * Real.log (logFactor K) / Real.log (Real.log 3)

theorem le_expSucc (K : Construction N ε) {D : ℝ} (hD : 0 ≤ D) : D ≤ expSucc K D := by
  have h1 : 0 < Real.log (Real.log 3) := Real.log_pos YMFlow.Lib.Misc.one_lt_log_three
  have h2 : 0 ≤ Real.log (logFactor K) := Real.log_nonneg (one_le_logFactor K)
  unfold expSucc
  have := div_nonneg (mul_nonneg hD h2) h1.le
  linarith

/-- **The rescaled ball lies in a ball at the scale `ℓ_{m+1}`**: `r(log β_m)^D ≤ (log β_{m+1})^{D'}`. -/
theorem rescaled_bound (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) {D : ℝ} (hD : 0 ≤ D) {x : ℝ}
    (hx : 0 ≤ x) (hxD : x ≤ Real.log (F.βs m) ^ D) :
    (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) * x ≤ Real.log (F.βs (m + 1)) ^ expSucc K D := by
  have h3 : 3 ≤ F.βs (m + 1) := YMFlow.Lib.Misc.three_le_beta hm1
  have h3' : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hr : (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (by positivity)
      ((div_le_one (by linarith)).2 (YMFlow.Lib.OneStep.beta_succ_le F hm1)) (by norm_num)
  have hL1 : Real.log 3 ≤ Real.log (F.βs (m + 1)) := Real.log_le_log (by norm_num) h3
  have hl3 := YMFlow.Lib.Misc.one_lt_log_three
  have hpos : 0 < Real.log (F.βs (m + 1)) := by linarith
  have hpos' : 0 ≤ Real.log (F.βs m) := Real.log_nonneg (by linarith)
  have hc := one_le_logFactor K
  have step1 : (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) * x ≤ Real.log (F.βs m) ^ D :=
    (mul_le_of_le_one_left hx hr).trans hxD
  have step2 : Real.log (F.βs m) ^ D ≤ (logFactor K * Real.log (F.βs (m + 1))) ^ D :=
    Real.rpow_le_rpow hpos' (log_le_logFactor F hm1) hD
  have step3 : (logFactor K) ^ D ≤ Real.log (F.βs (m + 1)) ^ (expSucc K D - D) := by
    have h1 : 0 < Real.log (Real.log 3) := Real.log_pos hl3
    have he : (logFactor K) ^ D = Real.log 3 ^ (expSucc K D - D) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
      congr 1
      unfold expSucc
      field_simp
      ring
    rw [he]
    exact Real.rpow_le_rpow (by linarith) hL1 (by linarith [le_expSucc K hD])
  calc _ ≤ _ := step1
    _ ≤ _ := step2
    _ = logFactor K ^ D * Real.log (F.βs (m + 1)) ^ D := Real.mul_rpow (by linarith) hpos.le
    _ ≤ Real.log (F.βs (m + 1)) ^ (expSucc K D - D) * Real.log (F.βs (m + 1)) ^ D :=
        mul_le_mul_of_nonneg_right step3 (Real.rpow_nonneg hpos.le _)
    _ = Real.log (F.βs (m + 1)) ^ expSucc K D := by
        rw [← Real.rpow_add hpos]
        ring_nf

/-- **The sums of (e.onestep) are the paper's** (the first clause of `OnestepOfOrder`), at every field of the
ball `|B| ≤ (log β_m)^D`, for `N ≥ 2`: from p.comparison (with the data `W_h = W_{m,h}`, any chart, any `n`)
and the remainders of order `u` at the level `m + 1` (in the ball of exponent `D'`). -/
theorem onestepSummable (hN : 2 ≤ N) (hComp : Comparison.Stmt N ε K) (H : HaarChart N)
    (Fd : PertFlow K q) {u : ℝ} (hu : 1 / 2 ≤ u) (hR : RemaindersOfOrder K q Fd.W u) {D : ℝ} (hD : 1 ≤ D)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Ω₀ : Type) [MeasurableSpace Ω₀]
    (P : MeasureTheory.Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N))
    (hZ : IsCentredGaussianField P Z (scalarCov (Gseq K.params m))) (B : Field ℤ (Lie N))
    (hB : ∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D) :
    ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
      OnestepSummable F m hm1 q Fd.W P Z B es Xs := by
  intro j hj es Xs
  obtain ⟨CW, CR, hdata⟩ := oneStepDataWith Fd hu hR
  obtain ⟨C, hC⟩ := hComp Fd.c Fd.Cj q u CW CR H 0 D hD 1 one_pos
  have hk := kernel_eq_Kseq hN Fd m
  have hZ' : IsCentredGaussianField P Z (scalarCov ((Fd.W m 0).kernel.gamma K.params)) := by
    rw [hk]
    exact hZ
  obtain ⟨hB1, -⟩ := hC (fun _ m _ => Fd.W m) hdata F m hm1 Ω₀ P Z hZ'
  obtain ⟨-, hsm, hsum⟩ := hB1 B hB
  obtain ⟨hPsi, hRG⟩ := hsum j hj es Xs
  unfold PsiDerivSummable at hPsi
  rw [hk] at hsm hPsi hRG
  obtain ⟨C', hC'⟩ := hR.2.2 (expSucc K D) (hD.trans (le_expSucc K (by linarith))) 1 one_pos
  have hA : ∀ e, ‖((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B) e‖ ≤
      Real.log (F.βs (m + 1)) ^ expSucc K D := by
    intro e
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg
      (by linarith [YMFlow.Lib.Misc.three_le_beta hm1]) (by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev])) _)]
    exact rescaled_bound F hm1 (by linarith) (norm_nonneg _) (hB e)
  obtain ⟨hsm1, hsum1⟩ := (hC' F (m + 1) hm1).1 _ hA
  exact ⟨hsm1, hsum1 j hj es Xs, hPsi.2.2.1, hPsi.2.1, hsm, hPsi.2.2.2.2.2.1, hPsi.2.2.2.2.2.2, hRG⟩

end YMFlow.M2.Proofs.OneStep
