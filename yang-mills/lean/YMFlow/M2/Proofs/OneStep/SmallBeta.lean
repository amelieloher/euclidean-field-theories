module

public import YMFlow.M2.Proofs.OneStep.StepThree
import YMFlow.Lib.OneStep.XM1

/-!
# p.onestep for bounded `β_m` (09:456-458)

Below a floor `β₀` the three terms of (e.onestep) have bounded norms: the first is at most the norm of `𝓡_{m+1}` in a
ball of exponent `D'` (the remainders are of order `u`), the second is l.gaussaverage, and the third is bounded since
`λ_m` is bounded and `½⟨B, K_{m+1}B⟩` is the second jet of `W_{m+1,0}`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2 MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- A norm (e.norm) with a smaller exponent of the weight, when the ball is mapped into the ball of the other norm. -/
theorem normDOf_le_of_ball {d d' : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞} {β β' D D' : ℝ}
    (hDD : D ≤ D') (φ : Field ℤ (Lie N) → Field ℤ (Lie N))
    (hφ : ∀ B, (∀ e, ‖B e‖ ≤ Real.log β ^ D) → ∀ e, ‖φ B e‖ ≤ Real.log β' ^ D')
    (h : ∀ j B es, d j B es ≤ d' j (φ B) es) : normDOf d β D ≤ normDOf d' β' D' := by
  unfold normDOf
  refine iSup₂_le fun j hj => iSup₂_le fun B hB => iSup_le fun e₁ => ?_
  refine le_trans (ENNReal.tsum_le_tsum fun es => ?_)
    (le_iSup₂_of_le j hj (le_iSup₂_of_le (φ B) (hφ B hB) (le_iSup_of_le e₁ le_rfl)))
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (h _ _ _)
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) hDD

/-- `coordDerivMax` of a multiple by a number of `[0,1]`, up to the sign. -/
private theorem coordDerivMax_le_of_abs {j : ℕ} {d d' : (Fin j → Lie N) → ℝ} (h : ∀ Xs, |d Xs| ≤ |d' Xs|) :
    coordDerivMax d ≤ coordDerivMax d' := by
  rw [YMFlow.Lib.Gaussian.coordDerivMax_eq]
  refine iSup_le fun as => le_trans ?_ (YMFlow.Lib.Gaussian.le_coordDerivMax d' as)
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h _)

/-- **Bounded `β_m`** (09:456-458). -/
theorem smallBetaBound (hN : 2 ≤ N) (hGA : GaussAverage.PartAvg N ε K) (Fd : PertFlow K q) {u : ℝ}
    (hu : 1 / 2 ≤ u) (hR : RemaindersOfOrder K q Fd.W u) : SmallBetaBound Fd := by
  intro D hD β₀
  have hu0 : 0 < u := by linarith
  obtain ⟨CW, CR, hdata⟩ := oneStepDataWith Fd hu hR
  obtain ⟨C₁, hC₁⟩ := hR.2.2 (expSucc K D) (hD.trans (le_expSucc K (by linarith))) u hu0
  obtain ⟨C₂, hC₂⟩ := hGA Fd.c Fd.Cj q u CW CR D hD u hu0
  obtain ⟨A, hA0, hA⟩ := exists_a_bound Fd
  obtain ⟨C₃, hC₃0, hC₃⟩ := normDOf_le_of_kap (N := N) (Fd.W 0 0).c_pos Fd.Cj q 2 (D := D) (by linarith)
  set Λ := 2 * (kappa N * Real.log K.b) + q * A with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have := YMFlow.Lib.Laplace.kappa_b_nonneg (K := K)
    positivity
  set M := Λ * (max (Real.log β₀) 0 ^ D) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨max C₁ 0 + max C₂ 0 + C₃ * M, fun F m hm1 Ω₀ _ P Z hZ hβ₀ => ?_⟩
  have h3β : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have h3β' : 3 ≤ F.βs (m + 1) := YMFlow.Lib.Misc.three_le_beta hm1
  have hk := kernel_eq_Kseq hN Fd m
  have hZ' : IsCentredGaussianField P Z (scalarCov ((Fd.W m 0).kernel.gamma K.params)) := by
    rw [hk]; exact hZ
  have hj : (Fd.W m 0).kernel.jmap K.params = Jseq K.params m := by rw [hk]; rfl
  -- the first term
  have t1 : normDOf (fun l (B : Field ℤ (Lie N)) es => coordDerivMax fun Xs => (F.βs (m + 1) / F.βs m) ^ ((l : ℝ) / 2) *
        ∑' i, dirDeriv (F.remTerm (m + 1) hm1 q (Fd.W (m + 1)) i)
          ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B) es Xs) (F.βs m) D ≤ ENNReal.ofReal (max C₁ 0) := by
    refine (normDOf_le_of_ball (le_expSucc K (by linarith))
      (fun B => (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B) (fun B hB => rescaled_ball F hm1 hD hB)
      (d' := fun _ A es => coordDerivMax fun Xs => ∑' i, dirDeriv (F.remTerm (m + 1) hm1 q (Fd.W (m + 1)) i) A es Xs)
      fun l B es => coordDerivMax_le_of_abs fun Xs => ?_).trans (((hC₁ F (m + 1) hm1).2).trans ?_)
    · have hr0 : 0 ≤ F.βs (m + 1) / F.βs m := by positivity
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0 _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.rpow_le_one hr0
          ((div_le_one (by linarith)).2 (YMFlow.Lib.OneStep.beta_succ_le F hm1)) (by positivity))
    · rw [neg_add_cancel, Real.rpow_zero, mul_one]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  -- the second term
  have t2 : normDOf (fun _ (B : Field ℤ (Lie N)) es => coordDerivMax fun Xs => -∑' p : F.RemIdx m q × (Fin _ → Link ℤ),
      remGaussTerm F m hm1.prev (Fd.W m) P Z (Jseq K.params m) B es Xs p.1 p.2) (F.βs m) D ≤
        ENNReal.ofReal (max C₂ 0) := by
    have h := ((hC₂ (fun _ m _ => Fd.W m) hdata F m hm1).2 Ω₀ P Z hZ').2
    rw [hj, neg_add_cancel, Real.rpow_zero, mul_one] at h
    refine (normDOf_le_of_ball le_rfl id (fun B hB => hB) fun l B es => coordDerivMax_le_of_abs fun Xs => ?_).trans
      (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    rw [abs_neg]
    rfl
  -- the third term
  have t3 : normDOf (fun l (B : Field ℤ (Lie N)) es => coordDerivMax fun Xs =>
      F.lambdaSeq q Fd.a m / 2 * quadDeriv (Kseq K.params (m + 1)) B l es Xs) (F.βs m) D ≤
        ENNReal.ofReal (C₃ * M) := by
    refine hC₃ (Fd.W (m + 1)) (F.βs m) M hM0
      (fun l B es Xs => F.lambdaSeq q Fd.a m / 2 * quadDeriv (Kseq K.params (m + 1)) B l es Xs)
      fun j _ B hB es as => ?_
    have hL1 : 1 ≤ Real.log (F.βs m) ^ D := one_le_log_rpow F hm1.prev (by linarith)
    have hX : ∀ i, ‖(fun i => lieBasis N (as i)) i‖ ≤ 1 := fun i => norm_basis _
    have h1 := abs_TT_le (Fd.W (m + 1) 0).toLocalTerms (d := 2) (n := 2) le_rfl hL1 hB (Nat.succ_pos j) es hX
    have h2 := TT_two (Fd.W (m + 1) 0).toLocalTerms (Fd.isFlow.2.2.2.1 (m + 1)).1 (Nat.succ_pos j) hL1 hB es hX
    have hlam := abs_lambda_le_const F hm1 (hA m)
    have hLle : Real.log (F.βs m) ^ D ≤ max (Real.log β₀) 0 ^ D :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith))
        ((Real.log_le_log (by linarith) hβ₀).trans (le_max_left _ _)) (by linarith)
    have hk0 : ∀ h, 0 ≤ kapS (Fd.W (m + 1) h).toLocalTerms 2 es := fun h => kapS_nonneg _ _ _
    have hle : kapS (Fd.W (m + 1) 0).toLocalTerms 2 es ≤ ∑ h, kapS (Fd.W (m + 1) h).toLocalTerms 2 es :=
      Finset.single_le_sum (f := fun h => kapS (Fd.W (m + 1) h).toLocalTerms 2 es) (fun h _ => hk0 h)
        (Finset.mem_univ 0)
    have e1 : F.lambdaSeq q Fd.a m / 2 * quadDeriv (Kseq K.params (m + 1)) B (j + 1) es (fun i => lieBasis N (as i)) =
        F.lambdaSeq q Fd.a m * TT (Fd.W (m + 1) 0).toLocalTerms 2 B es fun i => lieBasis N (as i) := by
      rw [h2]; ring
    rw [e1, abs_mul, hM, mul_assoc]
    refine mul_le_mul hlam (h1.trans ?_) (abs_nonneg _) hΛ0
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) hLle 2) hle (hk0 0) (by positivity)
  refine (normDOf_le_add3 (fun l (B : Field ℤ (Lie N)) es => coordDerivMax_add3 fun Xs => ?_) _ _).trans
    ((add_le_add (add_le_add t1 t2) t3).trans_eq ?_)
  · unfold onestepDerivZ
    rw [← sub_eq_add_neg]
  · have q1 := le_max_right C₁ 0
    have q2 := le_max_right C₂ 0
    rw [← ENNReal.ofReal_add q1 q2, ← ENNReal.ofReal_add (add_nonneg q1 q2) (mul_nonneg hC₃0 hM0)]

end YMFlow.M2.Proofs.OneStep
