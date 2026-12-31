module

public import YMFlow.M1.Proofs.Kcompare.NearInt

/-!
# Kcompare, helper: the bound in one setting (Step 4 of the note)

`near_integ`: in a setting of Definition 6.6 with `D = 10` and centre `o = e₁`, given the conclusions
of Statements 6.5 (scores), 6.14, 6.15, the row bound of `K'^Λ` and the energy side, the constant
`|K'^Λ(e₁,e₂) - (β'/α)K̃^Λ(e₁,e₂)|` is bounded by explicit quantities.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ}

/-- The pointwise hypotheses of `near_point` at `V`, from the scores and the bounds of `A`, `B`. -/
theorem point_hyps (hχ : CutoffSpec χ₀) (H : HaarChart N)
    (S : EventSetting F m hm1 c₁ χ₀ 10) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e₁ e₂ : Link (Torus (F.side (m + 1))))
    (hα : 1 < F.βs m) (hℓ : 1 ≤ Real.log (F.βs m))
    {c₂ Ct r E P₀ PZ Cp : ℝ} (hr : r = 2 * Real.log (F.βs m) ^ 27)
    (hEd : E = max Ct 0 * S.s * r ^ 2) (hPd : P₀ = Real.log (F.βs m) ^ 10 + CT K.params * r)
    (hPZd : PZ = Cp * Real.log (F.βs m) ^ 10)
    (hc₂s : S.s ≤ c₂ / r)
    (hTay : ∀ (r s : ℝ), 1 ≤ r → 0 < s → s ≤ c₂ / r → ∀ (A : Field (Torus (F.side m)) (Lie N))
      (B : Field (Torus (F.side (m + 1))) (Lie N)),
      (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ r) → (∀ f, ‖B f‖ ≤ r) →
      ∀ (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X : Lie N), ‖X‖ ≤ 1 →
        |Hessian.scoreL F m hm1 H s e₁ X A B - fF K.params e₁ X A B| ≤ Ct * s * r ^ 2 ∧
        |Hessian.scoreL F m hm1 H s e₂ X A B - fF K.params e₂ X A B| ≤ Ct * s * r ^ 2 ∧
        |Hessian.scoreL2 F m hm1 H s e₁ e₂ X X A B - (if e₁ = e₂ then inner ℝ X X else 0)| ≤
          Ct * s * r ^ 2)
    (hrow : ∀ f, ∑ f', |primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f f'| ≤ Cp)
    (hV2 : ∀ U, S.chi U V ≠ 0 → F.YsDomain m H S.s (S.Afld U V)) :
    (∀ U, S.chi U V ≠ 0 →
      |Hessian.scoreL F m hm1 H S.s e₁ S.Xstar (S.Afld U V) (S.Bfld V) -
          fF K.params e₁ S.Xstar (S.Afld U V) (S.Bfld V)| ≤ E ∧
      |Hessian.scoreL F m hm1 H S.s e₂ S.Xstar (S.Afld U V) (S.Bfld V) -
          fF K.params e₂ S.Xstar (S.Afld U V) (S.Bfld V)| ≤ E ∧
      |Hessian.scoreL2 F m hm1 H S.s e₁ e₂ S.Xstar S.Xstar (S.Afld U V) (S.Bfld V) -
          (if e₁ = e₂ then inner ℝ S.Xstar S.Xstar else 0)| ≤ E) ∧
    (∀ U, S.chi U V ≠ 0 →
      |fF K.params e₁ S.Xstar (S.Afld U V) (S.Bfld V)| ≤ P₀ ∧
        |fF K.params e₂ S.Xstar (S.Afld U V) (S.Bfld V)| ≤ P₀) ∧
    |∑ f, primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ f *
      inner ℝ S.Xstar (S.Bfld V f)| ≤ PZ := by
  have hL0 : 0 < Real.log (F.βs m) := Real.log_pos hα
  have hX : ‖S.Xstar‖ ≤ 1 := S.Xstar_norm.le
  have h27 : Real.log (F.βs m) ^ (2 * (10 : ℝ) + 7) = Real.log (F.βs m) ^ 27 := by
    rw [show (2 * (10 : ℝ) + 7) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h10 : Real.log (F.βs m) ^ (10 : ℝ) = Real.log (F.βs m) ^ 10 := Real.rpow_ofNat _ 10
  have hB : ∀ f, ‖S.Bfld V f‖ ≤ Real.log (F.βs m) ^ 10 := fun f => by
    have := norm_Bfld_le S hα V f
    rwa [h10] at this
  have hl10 : Real.log (F.βs m) ^ 10 ≤ r := by
    rw [hr]
    have : Real.log (F.βs m) ^ 10 ≤ Real.log (F.βs m) ^ 27 := pow_le_pow_right₀ hℓ (by norm_num)
    have : 0 ≤ Real.log (F.βs m) ^ 27 := by positivity
    linarith
  have hr1 : 1 ≤ r := le_trans (one_le_pow₀ hℓ) hl10
  have hA : ∀ U, S.chi U V ≠ 0 → ∀ e, ‖S.Afld U V e‖ ≤ r := fun U hU e => by
    have := norm_Afld_lt hχ S hL0 U V hU e
    rw [h27, ← hr] at this
    exact this.le
  have hs : 0 < S.s := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨fun U hU => ?_, fun U hU => ?_, ?_⟩
  · have hD := hV2 U hU
    have h := hTay r S.s hr1 hs hc₂s (S.Afld U V) (S.Bfld V) hD.2.1 (hA U hU)
      (fun f => (hB f).trans hl10) e₁ e₂ S.Xstar hX
    have hle : Ct * S.s * r ^ 2 ≤ E := by
      rw [hEd]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
        (sq_nonneg r)
    exact ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.trans hle⟩
  · rw [hPd]
    exact ⟨abs_fF_le K.params e₁ hX (hA U hU) (hB e₁) (by linarith),
      abs_fF_le K.params e₂ hX (hA U hU) (hB e₂) (by linarith)⟩
  · rw [hPZd]
    exact abs_Z_le _ e₁ hX hB (by positivity) (hrow e₁)

theorem sum_errK (M E P₀ PZ CE s b0 u bc : ℝ) :
    ∑ j, errK M E P₀ PZ CE s j * (![b0, u, u, u, bc] : Fin 5 → ℝ) j =
      1 * b0 + M ^ 2 * u + M * (P₀ + E) * u + PZ * M * u + CE * s ^ 2 * bc := by
  rw [Fin.sum_univ_five]; rfl

theorem near_integ (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (H : HaarChart N)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (S : EventSetting F m hm1 c₁ χ₀ 10) (e₁ e₂ : Link (Torus (F.side (m + 1))))
    (he₁ : e₁.1 = S.o) (he₂ : (pdist e₁.1 e₂.1 : ℝ) ≤ Real.log (F.βs m) ^ 4)
    (hRY : Real.log (F.βs m) ^ 4 ≤ (S.RY : ℝ))
    (hα : 1 < F.βs m) (hℓ : 1 ≤ Real.log (F.βs m))
    (hδ : 8 * S.s * Real.log (F.βs m) ^ 27 ≤ K.δ₀)
    {c₂ Ct r E P₀ PZ Cp M : ℝ} (hr : r = 2 * Real.log (F.βs m) ^ 27)
    (hEd : E = max Ct 0 * S.s * r ^ 2) (hPd : P₀ = Real.log (F.βs m) ^ 10 + CT K.params * r)
    (hPZd : PZ = Cp * Real.log (F.βs m) ^ 10) (hMd : M = Mloc K.params N + 1)
    (hc₂s : S.s ≤ c₂ / r)
    (hTay : ∀ (r s : ℝ), 1 ≤ r → 0 < s → s ≤ c₂ / r → ∀ (A : Field (Torus (F.side m)) (Lie N))
      (B : Field (Torus (F.side (m + 1))) (Lie N)),
      (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ r) → (∀ f, ‖B f‖ ≤ r) →
      ∀ (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X : Lie N), ‖X‖ ≤ 1 →
        |Hessian.scoreL F m hm1 H s e₁ X A B - fF K.params e₁ X A B| ≤ Ct * s * r ^ 2 ∧
        |Hessian.scoreL F m hm1 H s e₂ X A B - fF K.params e₂ X A B| ≤ Ct * s * r ^ 2 ∧
        |Hessian.scoreL2 F m hm1 H s e₁ e₂ X X A B - (if e₁ = e₂ then inner ℝ X X else 0)| ≤
          Ct * s * r ^ 2)
    (hpsd : (covMatT (N := N) (F.GammaL m hm1)).PosSemidef) (hCp : 0 ≤ Cp)
    (hrow : ∀ f, ∑ f', |primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) f f'| ≤ Cp)
    (hV2 : ∀ V ∈ S.𝒰, ∀ U, S.chi U V ≠ 0 → F.YsDomain m H S.s (S.Afld U V))
    {bH u b0 bc CE EC : ℝ}
    (hV3 : S.norm1U (hessZ H S e₁ e₂) ≤ ENNReal.ofReal bH)
    (hPoly : ∀ (𝒴 : Finset (Pt (Torus (F.side (m + 1)))))
      (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ),
      AdmissibleCentres S.o S.RY (F.βs m) 𝒴 → f.totalDegree ≤ 2 →
      IsLocalAt (F.side_succ hm1) f 𝒴 1 →
      S.norm1U (fun V => S.avg (localEval f) V - F.ZExp m hm1 (localEval f) (S.Bfld V)) ≤
        ENNReal.ofReal u)
    (hOne : S.norm1U (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ≤ ENNReal.ofReal b0)
    (hcsm : AEMeasurable (coordSum F m hm1 e₁ e₂) (F.law (m + 1) hm1))
    (hcs : S.norm1U (coordSum F m hm1 e₁ e₂) ≤ ENNReal.ofReal bc)
    (hCE : 0 ≤ CE) (hEC : 0 ≤ EC) (hbH : 0 ≤ bH) (hu : 0 ≤ u) (hb0 : 0 ≤ b0) (hbc : 0 ≤ bc)
    (hen : ∀ V ∈ S.𝒰, |dirDeriv (fun B' => S.hOf B' V) (S.Bfld V) ![e₁, e₂] ![S.Xstar, S.Xstar] -
        F.βs (m + 1) / F.βs m *
          (perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂ *
            inner ℝ S.Xstar S.Xstar)| ≤
      CE * S.s ^ 2 * coordSum F m hm1 e₁ e₂ V + EC) :
    |primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ e₂ -
        F.βs (m + 1) / F.βs m * perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂| ≤
      (E + E * (2 * P₀ + E) + E * (P₀ + E) + PZ * E + EC) +
        ∑ j, errK M E P₀ PZ CE S.s j * (![b0, u, u, u, bc] : Fin 5 → ℝ) j + bH := by
  have hs : 0 < S.s := Real.rpow_pos_of_pos (by linarith) _
  have hM0 : 0 < M := by rw [hMd]; linarith [Mloc_nonneg K.params N]
  have hMl : Mloc K.params N ≤ M := by rw [hMd]; linarith
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hE0 : 0 ≤ E := by rw [hEd]; exact mul_nonneg (mul_nonneg (le_max_right _ _) hs.le) (sq_nonneg r)
  have hP0 : 0 ≤ P₀ := by rw [hPd]; exact add_nonneg (by positivity) (mul_nonneg (CT_nonneg _) hr0)
  have hPZ0 : 0 ≤ PZ := by rw [hPZd]; positivity
  have hδ' : 8 * S.s * Real.log (F.βs m) ^ (2 * (10 : ℝ) + 7) ≤ K.δ₀ := by
    rw [show (2 * (10 : ℝ) + 7) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hδ
  have hX : ‖S.Xstar‖ ≤ 1 := S.Xstar_norm.le
  have hadm := admissible_pair S he₁ he₂ hRY
  have hm₁ : e₁.1 ∈ ({e₁.1, e₂.1} : Finset (Pt (Torus (F.side (m + 1))))) :=
    Finset.mem_insert_self _ _
  have hm₂ : e₂.1 ∈ ({e₁.1, e₂.1} : Finset (Pt (Torus (F.side (m + 1))))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hZb : ∀ j, S.norm1U (errZ S e₁ e₂ M j) ≤ ENNReal.ofReal ((![b0, u, u, u, bc] : Fin 5 → ℝ) j) := by
    intro j
    fin_cases j
    · exact hOne
    · exact hPoly _ _ hadm (totalDegree_polyF2 _ _ _ _ _)
        (isLocalAt_polyF2 K.params (F.side_succ hm1) hm₁ hm₂ hX hMl hM0)
    · exact hPoly _ _ hadm ((totalDegree_polyF _ _ _ _).trans (by norm_num))
        (isLocalAt_polyF K.params (F.side_succ hm1) hm₁ hX hMl hM0)
    · exact hPoly _ _ hadm ((totalDegree_polyF _ _ _ _).trans (by norm_num))
        (isLocalAt_polyF K.params (F.side_succ hm1) hm₂ hX hMl hM0)
    · exact hcs
  refine const_le_integ S _ _ bH (errK M E P₀ PZ CE S.s) (![b0, u, u, u, bc] : Fin 5 → ℝ)
    (errZ S e₁ e₂ M) (hessZ H S e₁ e₂) (errK_nonneg hM0.le hE0 hP0 hPZ0 hCE)
    (vec5_nonneg hb0 hu hu hu hbc) (by positivity) hbH
    (errZ_meas hL hχ S hpsd e₁ e₂ M hcsm) hZb hV3 fun V hV => ?_
  obtain ⟨hsc, hF, hZ⟩ := point_hyps hχ H S V e₁ e₂ hα hℓ hr hEd hPd hPZd hc₂s hTay hrow (hV2 V hV)
  exact near_point hL hχ H S V e₁ e₂ hM0 hE0 hP0 hCE hpsd
    (fun U hU q => flat_of_chi hmul hinv hexp hχ S hα hδ' U V hU q) hsc hF hZ (hen V hV)

end YMFlow.M1.Kcompare
