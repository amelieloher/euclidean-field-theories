module

public import YMFlow.M2.Proofs.FixedField.S1.Hc2
public import YMFlow.M2.Proofs.FixedField.S1.Hess
public import YMFlow.M2.Proofs.FixedField.S1.Unique
public import YMFlow.M2.Proofs.FixedField.S1.RadiusEx
public import YMFlow.M2.Proofs.FixedField.S4.TEnv2
public import YMFlow.M2.Proofs.FixedField.P1.Spec
public import YMFlow.M2.Proofs.FixedField.P1.TWard2

/-!
# l.fixedfield (i), helper: `½ log det M(A) = -½ Σ_s log 𝒞(e^A)(s,s)` on a torus

`M(A)` (the symmetrised Hessian of `a ↦ Fa(A, a)`) is `critHessT(e^A, U_*(e^A))` in the free coordinates
(`SigOK.critHessT_eq`); this matrix is positive definite (`CritT.hessT`), so `log det = Re Tr log`
(`P1.trace_matHoloC_log`) `= -Σ_s logCfieldT(s,s)`. Hence near `0`, `𝓗 = 𝒲_1 - ½ Σ_s entT_s`
(`Hc_eventuallyEq`), first for a family at a radius where `SigOK` holds, then for any family (`Gc_Hc_eventuallyEq`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Matrix

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {A : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH : ℝ}

theorem iotaF_single (i : FreeT K.b (K.fineSide Lc) × LieIdx N) :
    iotaF K Lc (EuclideanSpace.single i 1) = atLink i.1.1 (lieBasis N i.2) := by
  have h := S4.iotaF_bsF (K := K) (Lc := Lc) i
  simpa [S4.bsF] using h

theorem Fa_eventually_psi (hs : SigOK K W Ustar A H δ C r r' cH 1) :
    (fun a => Fa K W Ustar (A, a)) =ᶠ[𝓝 0]
      fun a => PsiS K W Ustar A 1 (iotaF K Lc a) - PsiS K W Ustar A 1 0 := by
  have h2 : ∀ᶠ a in 𝓝 (0 : FE K Lc), ‖iotaF K Lc a‖ ≤ 3 * r := by
    have hc : Continuous (fun a : FE K Lc => ‖iotaF K Lc a‖) := continuous_norm.comp (iotaF K Lc).continuous
    have := hc.tendsto (0 : FE K Lc)
    simp only [map_zero, norm_zero] at this
    exact this.eventually (ge_mem_nhds (by linarith [hs.hr]))
  refine h2.mono fun a ha => ?_
  show Fa K W Ustar (A, a) = _
  rw [Fa_eq_GA hs.hR hs.hT hs.hrδ (fun f => by simpa using hs.vs f) ha]
  simp only [GA, PsiS, Lfull_one, one_smul]

theorem hessPsi_symm (hs : SigOK K W Ustar A H δ C r r' cH 1) (x y : Fld K Lc) :
    fderiv ℝ (fderiv ℝ (PsiS K W Ustar A 1)) 0 x y = fderiv ℝ (fderiv ℝ (PsiS K W Ustar A 1)) 0 y x :=
  (hs.smooth.isSymmSndFDerivAt (by simp; norm_num)) x y

theorem Mm_entry (hs : SigOK K W Ustar A H δ C r r' cH 1) (u v : FE K Lc) :
    iteratedFDeriv ℝ 2 (fun a => Fa K W Ustar (A, a)) 0 ![u, v] =
      fderiv ℝ (fderiv ℝ (PsiS K W Ustar A 1)) 0 (iotaF K Lc u) (iotaF K Lc v) := by
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (fun a => Fa K W Ustar (A, a)) 0 ![u, v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [h2, (Fa_eventually_psi hs).fderiv.fderiv_eq]
  have hc : fderiv ℝ (fun a => PsiS K W Ustar A 1 (iotaF K Lc a) - PsiS K W Ustar A 1 0) =
      fderiv ℝ (PsiS K W Ustar A 1 ∘ iotaF K Lc) := by
    funext a; exact fderiv_sub_const _
  rw [hc, S4.fd2_comp_clm (iotaF K Lc) (by rw [map_zero]; exact hs.smooth.of_le (by norm_num)), map_zero]

theorem Mm_eq_crit (hs : SigOK K W Ustar A H δ C r r' cH 1) :
    Mm K W Ustar A = (critHessT K (W 0) (expField A) (Ustar (expField A))).submatrix
      (eqvF K Lc).symm (eqvF K Lc).symm := by
  ext i j
  have hc := hs.critHessT_eq ((eqvF K Lc).symm i) ((eqvF K Lc).symm j)
  simp only [Vs, U0, one_smul] at hc
  rw [Matrix.submatrix_apply, hc, Mm, Mm_entry hs, Mm_entry hs, iotaF_single, iotaF_single,
    hessPsi_symm hs (atLink j.1.1 _)]
  simp only [eqvF, Equiv.coe_fn_symm_mk]
  ring

theorem crit_symm (hs : SigOK K W Ustar A H δ C r r' cH 1) (p p' : FreeLinkT K.b (K.fineSide Lc) N) :
    critHessT K (W 0) (expField A) (Ustar (expField A)) p p' =
      critHessT K (W 0) (expField A) (Ustar (expField A)) p' p := by
  have hc := hs.critHessT_eq p p'
  have hc' := hs.critHessT_eq p' p
  simp only [Vs, U0, one_smul] at hc hc'
  rw [hc, hc', hessPsi_symm hs]

theorem crit_posDef (hs : SigOK K W Ustar A H δ C r r' cH 1) (hcH : 0 < cH) :
    (critHessT K (W 0) (expField A) (Ustar (expField A))).PosDef := by
  have hvs : ∀ f, absSU (expField A f) ≤ r' := fun f => by simpa [Vs] using hs.vs f
  have hge := hs.hT.hessT _ hvs _ (hs.hT.crit _ hvs).2.1
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext p p'
    simp only [conjTranspose_apply, star_trivial]
    exact crit_symm hs p' p
  · have h1 := hge x
    have hq : star x ⬝ᵥ (critHessT K (W 0) (expField A) (Ustar (expField A)) *ᵥ x) =
        ∑ p, ∑ p', x p * critHessT K (W 0) (expField A) (Ustar (expField A)) p p' * x p' := by
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by ring
    have hpos : 0 < ∑ p, x p ^ 2 := by
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
      exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hp))) (Finset.single_le_sum (f := fun p => x p ^ 2)
        (fun p _ => sq_nonneg _) (Finset.mem_univ p))
    rw [hq]
    nlinarith

theorem logdet_Mm (hs : SigOK K W Ustar A H δ C r r' cH 1) (hcH : 0 < cH) :
    Real.log (Mm K W Ustar A).det =
      -∑ s, logCfieldT K (W 0) (expField A) (Ustar (expField A)) s s := by
  rw [Mm_eq_crit hs, Matrix.det_submatrix_equiv_self, ← P1.trace_matHoloC_log (crit_posDef hs hcH)]
  simp only [logCfieldT, Matrix.neg_apply, Matrix.map_apply, Finset.sum_neg_distrib, neg_neg]

/-- The `ℓ`-form of `𝓗` for a family where `SigOK` holds near `0`. -/
theorem Hc_eventually_sig (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr : 0 < r) (hr' : 0 < r') (hcH : 0 < cH) :
    Hc K W Ustar =ᶠ[𝓝 0] fun A =>
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1), Wc K W Ustar h A -
        1 / 2 * ∑ s, logCfieldT K (W 0) (expField A) (Ustar (expField A)) s s := by
  have hb : ∀ᶠ A in 𝓝 (0 : Field (Torus Lc) (Lie N)), ‖A‖ ≤ min r' (2 * δ) := by
    have := (continuous_norm (E := Field (Torus Lc) (Lie N))).tendsto 0
    rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds (lt_min hr' (by linarith [hR.δ_pos])))
  refine hb.mono fun A hA => ?_
  have hs : SigOK K W Ustar A H δ C r r' cH 1 :=
    ⟨hN, hR, hT, hrδ, hr, by simpa using hA.trans (min_le_left _ _),
      by simpa using hA.trans (min_le_right _ _)⟩
  show Hc K W Ustar A = _
  rw [Hc, logdet_Mm hs hcH]
  ring

/-- **Near `0`, `𝓗 = Σ_{h=1} 𝒲_h - ½ Σ_s log 𝒞(e^·)(s,s)`** for a critical family at fixed radii. -/
theorem Hc_eventuallyEq (hN : 0 < N) (H : HaarChart N) {r₀ r'₀ cH₀ : ℝ}
    (hB₀ : CritField.Body K (W 0) r₀ r'₀) (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    {U₀ : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hT₀ : CritT K (W 0) Lc r₀ r'₀ cH₀ U₀) :
    Hc K W U₀ =ᶠ[𝓝 0] fun A =>
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1), Wc K W U₀ h A -
        1 / 2 * ∑ s, logCfieldT K (W 0) (expField A) (U₀ (expField A)) s s := by
  obtain ⟨δ, C, hR⟩ := exists_rad K W Lc H
  have hδ := hR.δ_pos
  have hC := hR.one_le_C
  have hC3 : 0 < 3 * C := by positivity
  set r := min r₀ (δ / (3 * C)) with hrdef
  have hr : 0 < r := lt_min hr₀ (div_pos hδ hC3)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrδ : 3 * C * r ≤ δ := by
    have : r ≤ δ / (3 * C) := min_le_right _ _
    rw [le_div_iff₀ hC3] at this; linarith
  obtain ⟨s, hs, hBs⟩ := hcrit r hr hrr₀
  have hr' : 0 < min s r'₀ := lt_min hs hr'₀
  obtain ⟨cH, hcH, hT⟩ := critT_of_body hr' (hBs _ hr' (min_le_left _ _))
  obtain ⟨Ustar, hU⟩ := hT Lc
  have heq := ustar_eq_of_body hB₀ hU hrr₀ hT₀.crit
  have hρ : 0 < min (min s r'₀) r'₀ := lt_min hr' hr'₀
  obtain ⟨-, hH⟩ := Gc_Hc_eventuallyEq (W := W) hN hρ heq
  have hev : ∀ᶠ A in 𝓝 (0 : Field (Torus Lc) (Lie N)), Ustar (expField A) = U₀ (expField A) :=
    (eventually_small hN hρ).mono fun A hA => heq _ (by simpa [Vs] using hA)
  refine (hH.symm.trans (Hc_eventually_sig hN hR hU hrδ hr hr' hcH)).trans (hev.mono fun A hA => ?_)
  simp only [Wc, hA]

end YMFlow.M2.Proofs.FixedField.P3
