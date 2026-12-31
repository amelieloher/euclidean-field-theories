module

public import YMFlow.M2.Proofs.OneStep.Assembly

/-!
# p.onestep for `N ≥ 2`, from the three estimates of `Assembly.lean`

`onestep_of_bounds`: the conclusion `OnestepOfOrder K q Fd.a Fd.W (u + 1/2)` from p.comparison (`n = 2q+1`;
since `u ≤ q + 1/2`, `min(u + 1/2, q + 1) = u + 1/2`, 09:460), l.gaussaverage (the order `u` of `E𝓡_m`),
l.torusmoment (Step 2), the remainders of order `u` (the summability clauses and the action terms at the
fields of the norm), and the estimates `StepOneBound`, `StepThreeBound`, `SmallBetaBound`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2 MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

private theorem ofReal_le_max' (C x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (C * x) ≤ ENNReal.ofReal (max C 0 * x) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)

/-- Below the floor: `1 ≤ β₀^v β^{-v+ε}` for `1 ≤ β ≤ β₀`, `v ≥ 0`, `ε ≥ 0`. -/
private theorem one_le_floor {β β₀ v ε₁ : ℝ} (hβ : 1 ≤ β) (hβ₀ : β ≤ β₀) (hv : 0 ≤ v) (hε : 0 ≤ ε₁) :
    1 ≤ β₀ ^ v * β ^ (-v + ε₁) := by
  have hβp : 0 < β := by linarith
  rw [Real.rpow_add hβp, Real.rpow_neg hβp.le]
  have h1 : β ^ v ≤ β₀ ^ v := Real.rpow_le_rpow hβp.le hβ₀ hv
  have h2 : 1 ≤ β ^ ε₁ := Real.one_le_rpow hβ hε
  have h3 : 0 < β ^ v := Real.rpow_pos_of_pos hβp v
  calc (1 : ℝ) = β ^ v * (β ^ v)⁻¹ * 1 := by field_simp
    _ ≤ β₀ ^ v * (β ^ v)⁻¹ * β ^ ε₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 h3.le)) h2 zero_le_one
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (inv_nonneg.2 h3.le))
    _ = _ := by ring

/-- **p.onestep for `N ≥ 2`**, from the estimates of Steps 1 and 3 and of bounded `β_m`. -/
theorem onestep_of_bounds (hN : 2 ≤ N) (hComp : Comparison.Stmt N ε K) (hGA : GaussAverage.Stmt N ε K)
    (hTM : TorusMoment.Stmt N ε K) (H : HaarChart N) (Fd : PertFlow K q) {u : ℝ} (hu : 1 / 2 ≤ u)
    (huq : u ≤ (q : ℝ) + 1 / 2) (hR : RemaindersOfOrder K q Fd.W u) (h1 : StepOneBound Fd H)
    (h3 : StepThreeBound Fd) (hs : SmallBetaBound Fd) : OnestepOfOrder K q Fd.a Fd.W (u + 1 / 2) := by
  refine ⟨by linarith, fun D hD ε₁ hε₁ => ?_⟩
  have hε' : 0 < ε₁ / 2 := half_pos hε₁
  obtain ⟨CW, CR, hdata⟩ := oneStepDataWith Fd hu hR
  obtain ⟨CΨ, hCΨ⟩ := hComp Fd.c Fd.Cj q u CW CR H (2 * q + 1) D hD (ε₁ / 2) hε'
  obtain ⟨CΨ2, hCΨ2⟩ := hComp Fd.c Fd.Cj q u CW CR H (2 * q + 1) 2 one_le_two (ε₁ / 2) hε'
  obtain ⟨CE, hCE⟩ := hGA.2.2 Fd.c Fd.Cj q u CW CR 2 one_le_two (ε₁ / 2) hε'
  obtain ⟨β₁, C1, hC1⟩ := h1 D hD (ε₁ / 2) hε'
  obtain ⟨β₂, C2, hC2⟩ := h1 2 one_le_two (ε₁ / 2) hε'
  obtain ⟨β₃, C3, hC3⟩ := h3 D hD (ε₁ / 2) hε'
  obtain ⟨Cs, hCs⟩ := hs D hD (max (max (max β₁ β₂) β₃) 3)
  set β₀ := max (max (max β₁ β₂) β₃) 3 with hβ₀
  set v := u + 1 / 2 with hv
  set Cl := (max CΨ2 0 + max CE 0 + max C2 0) / 2 with hCl
  have hCl0 : 0 ≤ Cl := by
    have := le_max_right CΨ2 0; have := le_max_right CE 0; have := le_max_right C2 0
    rw [hCl]; linarith
  have hA0 : 0 ≤ max CΨ 0 + max C1 0 + max C3 0 * Cl := by
    have := le_max_right CΨ 0; have := le_max_right C1 0
    have := mul_nonneg (le_max_right C3 0) hCl0
    linarith
  refine ⟨max Cs 0 * β₀ ^ v + (max CΨ 0 + max C1 0 + max C3 0 * Cl),
    fun F m hm1 Ω₀ _ P Z hZ => ⟨fun B hB => onestepSummable hN hComp H Fd hu hR hD F m hm1 Ω₀ P Z hZ B hB, ?_⟩⟩
  have hk := kernel_eq_Kseq hN Fd m
  have hZ' : IsCentredGaussianField P Z (scalarCov ((Fd.W m 0).kernel.gamma K.params)) := by
    rw [hk]; exact hZ
  have h3β : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hβ1 : 1 ≤ F.βs m := by linarith
  have hβp : 0 < F.βs m := by linarith
  have hpow : 0 ≤ F.βs m ^ (-v + ε₁) := Real.rpow_nonneg hβp.le _
  have hb0 : 0 ≤ β₀ ^ v := Real.rpow_nonneg (by rw [hβ₀]; exact le_trans (by norm_num) (le_max_right _ _)) _
  by_cases hbig : β₀ ≤ F.βs m
  swap
  · -- bounded `β_m`
    push Not at hbig
    refine (hCs F m hm1 Ω₀ P Z hZ hbig.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have hkey := one_le_floor (v := v) (ε₁ := ε₁) hβ1 hbig.le (by rw [hv]; linarith) hε₁.le
    have hm0 := le_max_left Cs 0
    have hm0' := le_max_right Cs 0
    nlinarith [mul_nonneg hA0 hpow, mul_le_mul_of_nonneg_left hkey hm0']
  -- `β_m` above the floor
  have hb1 : β₁ ≤ F.βs m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hbig
  have hb2 : β₂ ≤ F.βs m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hbig
  have hb3 : β₃ ≤ F.βs m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
  obtain ⟨hB1, hΨ⟩ := hCΨ (fun _ m _ => Fd.W m) hdata F m hm1 Ω₀ P Z hZ'
  obtain ⟨-, hΨ2⟩ := hCΨ2 (fun _ m _ => Fd.W m) hdata F m hm1 Ω₀ P Z hZ'
  obtain ⟨-, hE⟩ := (hCE (fun _ m _ => Fd.W m) hdata F m hm1).2 Ω₀ P Z hZ'
  have hj : (Fd.W m 0).kernel.jmap K.params = Jseq K.params m := by rw [hk]; rfl
  rw [hj] at hE
  have hmin : min (u + 1 / 2) ((((2 * q + 1 : ℕ) : ℝ) + 1) / 2) = v := by
    rw [hv]; refine min_eq_left ?_; push_cast; linarith
  rw [hmin] at hΨ hΨ2
  -- exponents
  have e1 : F.βs m ^ (-v + ε₁ / 2) ≤ F.βs m ^ (-v + ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have e2 : F.βs m ^ (-((q : ℝ) + 1) + ε₁ / 2) ≤ F.βs m ^ (-v + ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by rw [hv]; linarith)
  have e3 : F.βs m ^ (-v + ε₁ / 2) ≤ F.βs m ^ (-u + ε₁ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by rw [hv]; linarith)
  have e4 : F.βs m ^ (-((q : ℝ) + 1) + ε₁ / 2) ≤ F.βs m ^ (-u + ε₁ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have e5 : F.βs m ^ (-u + ε₁ / 2) * F.βs m ^ (-(1 : ℝ) / 2 + ε₁ / 2) = F.βs m ^ (-v + ε₁) := by
    rw [← Real.rpow_add hβp, hv]; ring_nf
  have p1 := Real.rpow_nonneg hβp.le (-v + ε₁ / 2)
  have p2 := Real.rpow_nonneg hβp.le (-((q : ℝ) + 1) + ε₁ / 2)
  have p3 := Real.rpow_nonneg hβp.le (-u + ε₁ / 2)
  have p4 := Real.rpow_nonneg hβp.le (-(1 : ℝ) / 2 + ε₁ / 2)
  -- Step 2
  have hl := abs_lambda_le_of hN hTM Fd H F m hm1 P Z
    (mul_nonneg (le_max_right CΨ2 0) p1) (mul_nonneg (le_max_right CE 0) p3)
    (mul_nonneg (le_max_right C2 0) p2) (hΨ2.trans (ofReal_le_max' _ _ p1)) (hE.trans (ofReal_le_max' _ _ p3))
    ((hC2 F m hm1 hb2).trans (ofReal_le_max' _ _ p2))
  have hl' : |F.lambdaSeq q Fd.a m| ≤ Cl * F.βs m ^ (-u + ε₁ / 2) := by
    refine hl.trans ?_
    rw [hCl]
    have := mul_le_mul_of_nonneg_left e3 (le_max_right CΨ2 0)
    have := mul_le_mul_of_nonneg_left e4 (le_max_right C2 0)
    nlinarith
  -- the decomposition
  have hdec := normDOf_le_add3' (β := F.βs m) (D := D)
    (d := fun _ B es => coordDerivMax fun Xs => onestepDerivZ F m hm1 q Fd.a Fd.W P Z B es Xs)
    (d1 := fun _ B es => coordDerivMax fun Xs => PsiDerivZ F m hm1 (Fd.W m) H (2 * q + 1) P Z B es Xs)
    (d2 := fun _ B es => coordDerivMax fun Xs => stepOneDeriv Fd F m H (2 * q + 1) B es Xs)
    (d3 := fun _ B es => coordDerivMax fun Xs => stepThreeDeriv Fd F m B es Xs)
    (fun j hj B hB es => coordDerivMax_add3 fun Xs => onestep_decomp hN Fd F m hm1 H (2 * q + 1) P Z B es Xs
      (((hB1 B hB).2.2 j hj es Xs).1.1.of_abs) (fun h => actTerm_summable Fd hR hD F m hm1 hB hj es Xs h))
  refine hdec.trans ?_
  have t1 : psiNormD F m hm1 (Fd.W m) H (2 * q + 1) P Z D ≤ ENNReal.ofReal (max CΨ 0 * F.βs m ^ (-v + ε₁)) :=
    hΨ.trans ((ofReal_le_max' _ _ p1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e1 (le_max_right _ _))))
  have t2 := (hC1 F m hm1 hb1).trans ((ofReal_le_max' _ _ p2).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e2 (le_max_right C1 0))))
  have t3' : C3 * |F.lambdaSeq q Fd.a m| * F.βs m ^ (-(1 : ℝ) / 2 + ε₁ / 2) ≤
      max C3 0 * Cl * F.βs m ^ (-v + ε₁) := by
    rw [← e5]
    have a1 := mul_le_mul_of_nonneg_right (le_max_left C3 0) (mul_nonneg (abs_nonneg (F.lambdaSeq q Fd.a m)) p4)
    have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl' p4) (le_max_right C3 0)
    nlinarith
  have t3 := (hC3 F m hm1 hb3).trans (ENNReal.ofReal_le_ofReal t3')
  refine (add_le_add (add_le_add t1 t2) t3).trans ?_
  have q1 := mul_nonneg (le_max_right CΨ 0) hpow
  have q2 := mul_nonneg (le_max_right C1 0) hpow
  have q3 := mul_nonneg (mul_nonneg (le_max_right C3 0) hCl0) hpow
  rw [← ENNReal.ofReal_add q1 q2, ← ENNReal.ofReal_add (add_nonneg q1 q2) q3]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_nonneg (le_max_right Cs 0) hb0
  nlinarith [mul_nonneg this hpow]

end YMFlow.M2.Proofs.OneStep
