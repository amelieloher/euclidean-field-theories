module

public import YMFlow.M2.Proofs.Polynomials.CovBound
public import YMFlow.M2.Proofs.Polynomials.Consts
public import YMFlow.M2.Proofs.Polynomials.RGlob
public import YMFlow.M2.Proofs.Polynomials.Gauss
public import YMFlow.Lib.Poly.PA1
public import YMFlow.Lib.Poly.PC2
public import YMFlow.Lib.OneStep.PC1
public import YMFlow.Lib.SUChart.SUChart08

/-!
# l.polynomials, the covariance (`PartCov`)

`cov[f(JB+Z,B), 𝓡(JB+Z)] = E[𝓜_𝓡 f(JB+Z,B)]` (x.gaussequation (e.covformula)), and
`|E[𝓜_𝓡 f]| ≤ Σ_{e,e'} |Γ(e,e')| ‖f_{[e]}‖_{L²} ‖∂_{e'}𝓡‖_{L²}` (`CovBound`): the brackets of the local polynomial
have coefficient sums `≤ C` (library `sum_nrm_bracket_le`), their Gaussian `L²` norms are `≤ C (log β_m)^{Dd}`, the
derivatives of `𝓡` at `JB + Z` are `≤ Cβ_m^{-u+ε/2}` in `L²` (l.gaussaverage on the torus), and
`(log β_m)^{Dd} ≤ Cβ_m^{ε/2}`. The rows of `Γ^Λ`, `J^Λ` are summable uniformly in the data (l.fluctuation (vi)).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Polynomials

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `Γ^Λ` is symmetric: `M^Λ` is positive definite (x.gaussequation). -/
theorem gamma_symm_data (hGE : M2.GaussEquation.Stmt N ε K) {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj)
    {C : ℝ} (hW0 : SecondDerivBounds W0.toLocalTerms C) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (e e' : Link (Torus (F.side m))) :
    torusGamma K W0 (F.side (m + 1)) (F.side m) e e' = torusGamma K W0 (F.side (m + 1)) (F.side m) e' e := by
  have hH := ((hGE.1 c Cj W0 C hW0 F m hm1).1.1).inv
  unfold torusGamma gammaT
  by_cases h : ¬ inTreeT K.params.b e ∧ ¬ inTreeT K.params.b e'
  · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
    have := hH.apply ⟨e', h.2⟩ ⟨e, h.1⟩
    simpa using this
  · rw [dif_neg h, dif_neg fun h' => h ⟨h'.2, h'.1⟩]

/-- The coefficient sums of the brackets of a polynomial (library `sum_nrm_bracket_le` at the rate `0`). -/
theorem sum_bracket_le {Lc Lf : ℕ+} (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) {CΓ RJ : ℝ} (hC0 : 0 ≤ CΓ) (hΓ : ∀ x y, |Γ x y| ≤ CΓ)
    (hRJ0 : 0 ≤ RJ) (hRJ : ∀ x, ∑ f, |J x f| ≤ RJ) {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}
    (hP : P.DegLE d) {M : ℝ} (hM : ∑ a ∈ Finset.range (d + 1), ∑ s, |P a s| ≤ M) :
    ∑ e, ∑ α : LieIdx N, ∑ a ∈ Finset.range (d + 1),
        ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |MFam.bracket Γ J P e α a s| ≤
      (d + 1) * ((1 + RJ) ^ d * (YMFlow.Lib.Poly.heatC CΓ d * ((d + 1) * M))) := by
  set pos := M2.posAllT 1 Lc Lf
  have hnrm : ∀ {k : ℕ} (F : (Fin k → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N) → ℝ) (ρ0 : ℕ),
      YMFlow.Lib.Poly.nrm pos ∅ 0 ρ0 F = ∑ s, |F s| := fun F ρ0 => by
    simp [YMFlow.Lib.Poly.nrm]
  have htot : YMFlow.Lib.Poly.tot pos ∅ 0 0 P d ≤ M := by
    simpa [YMFlow.Lib.Poly.tot, hnrm] using hM
  have hK : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∑ b, |slotTheta J ϑ a b| *
      Real.exp (0 * (pdist (pos a) (pos b) : ℕ)) ≤ 1 + RJ := fun ϑ hϑ a => by
    simpa using sum_abs_slotTheta_le hRJ0 hRJ hϑ a
  rw [Finset.sum_comm]
  have hsw : ∀ α : LieIdx N, ∑ e, ∑ a ∈ Finset.range (d + 1),
      ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |MFam.bracket Γ J P e α a s| =
      ∑ a ∈ Finset.range (d + 1), ∑ e, ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N,
        |MFam.bracket Γ J P e α a s| := fun α => Finset.sum_comm
  simp_rw [hsw]
  rw [Finset.sum_comm]
  have hle : ∀ a ∈ Finset.range (d + 1), ∑ α : LieIdx N, ∑ e,
      ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |MFam.bracket Γ J P e α a s| ≤
      (1 + RJ) ^ d * (YMFlow.Lib.Poly.heatC CΓ d * ((d + 1) * M)) := by
    intro a ha
    have h := YMFlow.Lib.Poly.sum_nrm_bracket_le (pos := pos) (Ys := ∅) le_rfl Γ J hC0 hΓ
      (by linarith) hK hP a
    simp only [hnrm] at h
    rw [Finset.sum_comm]
    refine h.trans ?_
    have hH := YMFlow.Lib.Poly.heatC_nonneg hC0 d
    have ha' : a ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have h1 : (1 + RJ) ^ a ≤ (1 + RJ) ^ d := pow_le_pow_right₀ (by linarith) ha'
    have h2 : 0 ≤ YMFlow.Lib.Poly.tot pos ∅ 0 0 P d := YMFlow.Lib.Poly.tot_nonneg _ _ _ _
    calc (1 + RJ) ^ a * (YMFlow.Lib.Poly.heatC CΓ d * ((d + 1) * YMFlow.Lib.Poly.tot pos ∅ 0 0 P d))
        ≤ (1 + RJ) ^ d * (YMFlow.Lib.Poly.heatC CΓ d * ((d + 1) * M)) := by
          gcongr
    _ = _ := rfl
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- From an `ENNReal` bound of `‖x‖ₑ` by a product of real numbers to a real bound of `|x|`. -/
theorem abs_le_of_enorm_le' {x X τ R : ℝ} {k : ℕ} (hX : 0 ≤ X) (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    (h : ‖x‖ₑ ≤ ENNReal.ofReal X * ((k : ℝ≥0∞) * ENNReal.ofReal τ) * ENNReal.ofReal R) :
    |x| ≤ X * ((k : ℝ) * τ) * R := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hX,
    ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

/-- **l.polynomials, the covariance** (`PartCov`): `|cov[f(JB+Z,B), 𝓡(JB+Z)]| ≤ C β_m^{-u+ε₁}` on `𝒰`. -/
theorem partCov (hGE : M2.GaussEquation.Stmt N ε K) (hPB : M2.PolyBridge.Stmt N) (hNE : M2.NormEquiv.Stmt N)
    (hGA : M2.GaussAverage.Stmt N ε K) (hR : M2.Remainder.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) :
    M2.Polynomials.PartCov N ε K := by
  intro c Cj q u CW CR c₁ _ χ₀ _ D hD ν hν d
  by_cases hc : 0 < c
  swap
  · exact ⟨0, fun _ _ => ⟨0, fun W _ F m hm1 _ _ _ _ _ _ _ => absurd (W F m hm1.prev 0).c_pos hc⟩⟩
  obtain ⟨c₀, CΓ, hc₀, hCΓ, hdec⟩ := exists_decay classFact hFl hc Cj CW
  have hCΓ0 : 0 ≤ CΓ := by linarith
  obtain ⟨R1, hR1, hR1S⟩ : ∃ R1 : ℝ, 1 ≤ R1 ∧ CΓ * (4 * YMFlow.Lib.LatticeSym.ptSum c₀) ≤ R1 :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hdim0 : (0 : ℝ) ≤ (Fintype.card (LieIdx N) : ℝ) := Nat.cast_nonneg _
  obtain ⟨DT, hDT1, hDTD, hDTc⟩ : ∃ DT : ℝ, 1 ≤ DT ∧ D + 1 ≤ DT ∧
      (Fintype.card (LieIdx N) : ℝ) * CΓ ≤ DT :=
    ⟨max (D + 1) ((Fintype.card (LieIdx N) : ℝ) * CΓ), (by linarith : (1 : ℝ) ≤ D + 1).trans (le_max_left _ _),
      le_max_left _ _, le_max_right _ _⟩
  refine ⟨Real.exp R1, fun ε₁ hε₁ => ?_⟩
  obtain ⟨CT, hCT⟩ := hGA.2.1 c Cj q u CW CR DT hDT1 (ε₁ / 2) (half_pos hε₁)
  obtain ⟨KL, hKL0, hKL⟩ := YMFlow.Lib.Misc.log_rpow_le (D := D * d) (by positivity) (half_pos hε₁)
  have hg := gam_nonneg d
  have hH := YMFlow.Lib.Poly.heatC_nonneg hCΓ0 d
  refine ⟨(1 + R1 + Real.sqrt CΓ * gam d) ^ d * KL *
    ((d + 1) * ((1 + R1) ^ d * (YMFlow.Lib.Poly.heatC CΓ d * ((d + 1) * 1)))) *
    (Fintype.card (LieIdx N) : ℝ) * max CT 0 * R1, ?_⟩
  intro W hW F m hm1 S 𝒴 f hβ _ hdeg hloc _ _ _ V _
  refine ⟨gaussCovDomain_data hGE hPB hNE hR hW F m hm1 𝒴 ν d f hdeg hloc (S.Bfld V), ?_⟩
  have hW0 : SecondDerivBounds (W F m hm1.prev 0).toLocalTerms CW := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  obtain ⟨hdΓ, hdJ⟩ := hdec (W F m hm1.prev 0) hW0 F m hm1
  have hrowΓ := fun e => (sum_abs_le_of_decay hc₀ hCΓ0 hdΓ e).trans hR1S
  have hrowJ := fun e => (sum_abs_J_le_of_decay (F.side_succ hm1) hc₀ hCΓ0 hdJ e).trans hR1S
  have habsΓ := abs_le_of_decay hc₀ hdΓ
  have hβ1 : 1 ≤ F.βs m := (Real.one_le_exp (by linarith)).trans hβ
  have hβ0 : 0 < F.βs m := by linarith
  have hLR : R1 ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hβ0).2 hβ
  have hL1 : 1 ≤ Real.log (F.βs m) := hR1.trans hLR
  have hL0 : 0 ≤ Real.log (F.βs m) := by linarith
  have hB := YMFlow.Lib.OneStep.Bfld_le S hL0 V
  have hLD : 1 ≤ Real.log (F.βs m) ^ D := Real.one_le_rpow hL1 (by linarith)
  have hρ0 : 0 ≤ R1 * Real.log (F.βs m) ^ D := by positivity
  have hJB := fun e => YMFlow.Lib.Poly.norm_applyJT_le
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V)
    (Real.rpow_nonneg hL0 D) hB e (hrowJ e)
  have hBρ : ∀ f, ‖S.Bfld V f‖ ≤ R1 * Real.log (F.βs m) ^ D := fun f =>
    (hB f).trans (le_mul_of_one_le_left (Real.rpow_nonneg hL0 D) hR1)
  have hJBT : ∀ e, ‖applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
      (S.Bfld V) e‖ ≤ Real.log (F.βs m) ^ DT := fun e => (hJB e).trans (by
    calc R1 * Real.log (F.βs m) ^ D ≤ Real.log (F.βs m) * Real.log (F.βs m) ^ D :=
          mul_le_mul_of_nonneg_right hLR (Real.rpow_nonneg hL0 D)
      _ = Real.log (F.βs m) ^ (D + 1) := by rw [Real.rpow_add_one (by linarith) D]; ring
      _ ≤ Real.log (F.βs m) ^ DT := Real.rpow_le_rpow_of_exponent_le hL1 hDTD)
  have hdiag : ∀ e, ∑ a, covMatT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (e, a) (e, a) ≤ DT := fun e => by
    simp only [covMatT, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (habsΓ e e)) hdim0).trans hDTc
  have hT := (hCT W hW F m hm1.prev _ hJBT _ hS hdiag).2.2 0 (by simp)
  have hτ : ∀ e', (∫⁻ x, coordDerivMax (fun Xs => dirDeriv (remainderR F m hm1.prev (W F m hm1.prev))
      (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) +
        fieldOfCoord x) (Fin.cons e' Fin.elim0 : Fin 1 → Link (Torus (F.side m))) Xs) ^ (2 : ℝ)
      ∂(multivariateGaussian 0 (covMatT (N := N)
        (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (max CT 0 * F.βs m ^ (-u + ε₁ / 2)) := by
    intro e'
    have h := (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0)).trans (hT e')
    refine le_trans ?_ (h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _))))
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      (tupleDiam (Fin.cons e' Fin.elim0 : Fin 1 → Link (Torus (F.side m))) : ℝ))]) (by linarith))
  obtain ⟨P, hPd, hPn, hP⟩ :=
    (hNE.2.2.2 K.b (F.side (m + 1)) (F.side m) (F.side_succ hm1) 𝒴 ν d).1 f hdeg hloc
  have hfP : localEval f = M2.PolyBridge.polyFn P d := funext fun A => funext fun B => (hP A B).symm
  have hM : ∑ a ∈ Finset.range (d + 1), ∑ s, |P a s| ≤ 1 :=
    ENNReal.ofReal_le_one.1 ((ofReal_sum_abs_le_polyLocNorm _ _ hν.le P d).trans hPn)
  have hRc : ContDiff ℝ 1 (remainderR F m hm1.prev (W F m hm1.prev)) :=
    (YMFlow.Lib.Taylor.contDiff_of_smoothSlices
      (hR.2.2.2.2.2.2.2 q c Cj F m hm1.prev (W F m hm1.prev) 0).1).of_le (by norm_num)
  have hcov := (hGE.2.2.1 c Cj (W F m hm1.prev 0) CW hW0 F m hm1 (localEval f)
    (fun A _ => remainderR F m hm1.prev (W F m hm1.prev) A) (YMFlow.Lib.SUChart.continuous_localEval f).measurable
    (YMFlow.Lib.Poly.interpHyp_localEval F m f)
    ((continuous_remainderR hR F m hm1.prev (W F m hm1.prev)).comp continuous_fst).measurable
    (interpHyp_remainderR hR F m hm1.prev (W F m hm1.prev)) (S.Bfld V)).2.2
  have hσ : ∀ i, Real.sqrt (covMatT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)) i i) ≤
      Real.sqrt CΓ := fun i => Real.sqrt_le_sqrt (by
    simp only [covMatT, if_true]; exact (le_abs_self _).trans (habsΓ _ _))
  have hmain := enorm_gaussExpT_MG_le hS hsym
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) hPd (0, 0) (Real.sqrt_nonneg _) hσ hρ0 hJB hBρ hrowΓ hRc hτ
  have hbr := sum_bracket_le _
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) hCΓ0 habsΓ (by linarith) hrowJ hPd hM
  rw [← hfP] at hmain
  rw [hcov]
  have hs0 : 0 ≤ Real.sqrt CΓ * gam d := mul_nonneg (Real.sqrt_nonneg _) hg
  have hK30 : 0 ≤ 1 + R1 + Real.sqrt CΓ * gam d := by linarith
  have hτ0 : 0 ≤ max CT 0 * F.βs m ^ (-u + ε₁ / 2) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hβ0.le _)
  have hSb0 : 0 ≤ ∑ e, ∑ α : LieIdx N, ∑ a ∈ Finset.range (d + 1),
      ∑ s : Fin a → MSlot (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N,
        |MFam.bracket (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) P e α a s| := by positivity
  have h1 := abs_le_of_enorm_le' (mul_nonneg (pow_nonneg (by linarith) _) hSb0) hτ0 (by linarith) hmain
  have hA : 1 + R1 * Real.log (F.βs m) ^ D + Real.sqrt CΓ * gam d ≤
      (1 + R1 + Real.sqrt CΓ * gam d) * Real.log (F.βs m) ^ D := by
    have := le_mul_of_one_le_right hs0 hLD
    nlinarith
  have hpow : (1 + R1 * Real.log (F.βs m) ^ D + Real.sqrt CΓ * gam d) ^ d ≤
      (1 + R1 + Real.sqrt CΓ * gam d) ^ d * (KL * F.βs m ^ (ε₁ / 2)) := by
    refine (pow_le_pow_left₀ (by linarith) hA d).trans ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hL0 D d]
    exact mul_le_mul_of_nonneg_left (hKL _ hβ1) (pow_nonneg hK30 _)
  calc _ ≤ _ := h1
    _ ≤ ((1 + R1 + Real.sqrt CΓ * gam d) ^ d * (KL * F.βs m ^ (ε₁ / 2))) *
          ((d + 1) * ((1 + R1) ^ d * (YMFlow.Lib.Poly.heatC CΓ d * ((d + 1) * 1)))) *
          ((Fintype.card (LieIdx N) : ℝ) * (max CT 0 * F.βs m ^ (-u + ε₁ / 2))) * R1 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hdim0 hτ0)) (by linarith)
      exact mul_le_mul hpow hbr hSb0 (mul_nonneg (pow_nonneg hK30 _) (by positivity))
    _ = _ := by
      rw [show -u + ε₁ = ε₁ / 2 + (-u + ε₁ / 2) by ring, Real.rpow_add hβ0 (ε₁ / 2) (-u + ε₁ / 2)]
      ring

end YMFlow.M2.Proofs.Polynomials
