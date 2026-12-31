module

public import YMFlow.M3.Proofs.Reduction.Rd

/-!
# l.reduction, helper: the derivative minus (e.reduction), and its size

With `D_R = ∂L[𝒢̇,𝒩̇] + ℱ^{-2χ^{⟨1⟩}_R} + ∂ℱ^{χ_R}[𝒢̇,𝒩̇]` (`[t²]`, over `T3`) the difference `D_R - (e.reduction)` is
`∂L[E,F]` (the reduction (V) with the vanishing variation of `fv_zero`; `red_eq`), and `|∂L[E,F]|` is smaller than every
power of `R⁻¹`, with constants which do not depend on the Haar chart (`est`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem cubT_one_sm {v : Lib.Ward.VD (FLab N) (GLab N)} {G1 G2 G3 : FLab N → FLab N → Lib.Ward.T3}
    (h : Lib.Ward.Sm fun p : Lib.Misc.Ix N × (Fin 5 → FLab N) => v.S (cellF p.1) (p.2 0) (p.2 1) * v.S (p.2 2) (p.2 3) (p.2 4) *
      G1 (cellF p.1) (p.2 2) * G2 (p.2 0) (p.2 3) * G3 (p.2 1) (p.2 4)) :
    Lib.Ward.Sm (VI.cubT v (fun _ => 1) G1 G2 G3) := (Sm.congr' h) fun _ => (one_smul ℝ _).symm

theorem ghT_one_sm {v : Lib.Ward.VD (FLab N) (GLab N)} {N1 N2 : GLab N → FLab N → Lib.Ward.T3} {G : FLab N → FLab N → Lib.Ward.T3}
    (h : Lib.Ward.Sm fun p : Lib.Misc.Ix N × FLab N × GLab N × FLab N × GLab N × FLab N => N1 p.2.2.1 p.2.2.2.1 *
      v.D1 (cellF p.1) p.2.2.2.1 p.2.2.2.2.1 * N2 p.2.2.2.2.1 p.2.2.2.2.2 * v.D1 p.2.1 p.2.2.2.2.2 p.2.2.1 *
      G (cellF p.1) p.2.1) :
    Lib.Ward.Sm (VI.ghT v (fun _ => 1) N1 N2 G) := (Sm.congr' h) fun _ => (one_smul ℝ _).symm

section Fund

variable {W0 : LocalTerms N c₀ Cj₀} (W1 : LocalTerms N c₁ Cj₁) {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
  (hM : (MdotKer X).PairSymm X ptSites linkSites)
include hF hχ hM

/-- **`D_R` minus (e.reduction) is `∂L[E,F]`.** -/
theorem red_eq (H : HaarChart N) {R : ℝ} (hR : 2 ≤ R) (hin : VI.Inner W0 W1 H X (G R) (nOf X (S R)))
    (hfv : VI.FV (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF)
      (Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R) - GchiKer χ X R).labFF) (Lib.Ward.tl (nOf X (S R)).labGF)
      (Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R) - NchiKer W0 χ X R).labGF) 2 = 0) :
    (VI.dL (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (GdotKer X).labFF) (Lib.Ward.tl (nOf X (S R)).labGF)
        (Lib.Ward.tl (NdotKer X).labGF) +
      VI.PsiT (vOne W0 W1 H X) (fun x => -2 * chiBr χ R 1 x) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (nOf X (S R)).labGF) +
      VI.PsiVT (vOne W0 W1 H X) (chiR χ R) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (GdotKer X).labFF) (Lib.Ward.tl (nOf X (S R)).labGF)
        (Lib.Ward.tl (NdotKer X).labGF)) 2 -
      (functionalPsi W0 X (fun x => -2 * chiBr χ R 1 x) (G R) (nOf X (S R)) 2 +
        functionalPsiVar W0 X (chiR χ R) (G R) (nOf X (S R)) (GdotKer X) (NdotKer X) 2 -
        functionalPsiVar W0 X (fun _ => 1) (G R) (nOf X (S R)) ((GdotKer X).cutoff linkSites linkSites (chiR χ R))
          ((NdotKer X).cutoff ptSites linkSites (chiR χ R)) 2 +
        functionalPsiVar W0 X (fun _ => 1) (G R) (nOf X (S R)) (GchiKer χ X R) (NchiKer W0 χ X R) 2) =
    (VI.dL (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF) (lineE X χ R) (Lib.Ward.tl (nOf X (S R)).labGF) (lineF W0 X χ R)) 2 := by
  have hR0 : 0 < R := by linarith
  obtain ⟨K, C, hC, hl⟩ := lbs W1 hF
  obtain ⟨lg, ln⟩ := lb_R hF hl hR
  have hl1 : 1 ≤ 1 + Real.log (R / 2) := by linarith [log_half_nonneg hR]
  have hA : 0 ≤ C * (1 + Real.log (R / 2)) := mul_nonneg hC (by linarith)
  have nL : ∀ i : FLab N, 0 ≤ Lib.Ward.wS linkSites i := fun i => zero_le_one.trans (Lib.Ward.wS_one_le _ i)
  have nP : ∀ i : GLab N, 0 ≤ Lib.Ward.wS ptSites i := fun i => zero_le_one.trans (Lib.Ward.wS_one_le _ i)
  have ld := hl.2.1.mono (le_mul_of_one_le_right hC hl1) nL nL
  have lnd := hl.2.2.2.mono (le_mul_of_one_le_right hC hl1) nP nL
  have h := str_one W0 W1 H X
  obtain ⟨B0, hB0, hb⟩ := chiBr_bd hχ
  have hψ1 : ∀ x, |(-2 * chiBr χ R 1 x)| ≤ 2 * B0 := fun x => by
    rw [abs_mul, abs_neg, abs_two]; exact mul_le_mul_of_nonneg_left (hb R hR0 x).1 zero_le_two
  have hz1 : ∀ x, 2 * R < enorm4 x → -2 * chiBr χ R 1 x = 0 := fun x hx => by rw [(hb R hR0 x).2 hx, mul_zero]
  have hψ2 : ∀ x, |chiR χ R x| ≤ 1 := Lib.Misc.chiR_abs hχ R
  have hz2 : ∀ x, 2 * R < enorm4 x → chiR χ R x = 0 := fun x hx => Lib.Misc.chiR_zero hχ hR0 hx.le
  have da : Lib.Ward.DecL (fun p : FLab N => midpt p.1) (fun p : FLab N => midpt p.1)
      (Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF) := decL_cut hχ R (gg_gdot hF) hR0
  have db : Lib.Ward.DecL (fun p : GLab N => ptR p.1) (fun p : FLab N => midpt p.1)
      (Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF) := decL_cut hχ R (gg_ndot hF W1) hR0
  have dc := decGchi W0 W1 hM R hχ hR0
  have dd' := decNchi W0 W1 hM R hχ hR0
  have P1 : VI.PsiSm (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF)
      (Lib.Ward.tl (nOf X (S R)).labGF) (Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF) :=
    VI.psiSm_dec h Lib.Ward.isWt_link Lib.Ward.isWt_pt (vS1 W0 W1 H X) (vS2 W0 W1 H X) (gg_g hF hR) (Lib.Ward.gg_n hF W1 hR) da db
  have P2 : VI.PsiSm (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (GchiKer χ X R).labFF)
      (Lib.Ward.tl (nOf X (S R)).labGF) (Lib.Ward.tl (NchiKer W0 χ X R).labGF) :=
    VI.psiSm_dec h Lib.Ward.isWt_link Lib.Ward.isWt_pt (vS1 W0 W1 H X) (vS2 W0 W1 H X) (gg_g hF hR) (Lib.Ward.gg_n hF W1 hR) dc dd'
  have sym : ∀ i j : FLab N, Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF i j -
      Lib.Ward.tl (GchiKer χ X R).labFF i j = Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF j i -
      Lib.Ward.tl (GchiKer χ X R).labFF j i := fun i j => by
    rw [line_Gchi]
    show chiR χ R (midpt i.1 - midpt j.1) • Lib.Ward.tl (GdotKer X).labFF i j - (lineA X χ R i j + lineA X χ R j i) =
      chiR χ R (midpt j.1 - midpt i.1) • Lib.Ward.tl (GdotKer X).labFF j i - (lineA X χ R j i + lineA X χ R i j)
    rw [← chiR_neg χ R (midpt j.1 - midpt i.1), neg_sub, sym_gdot hF i j, add_comm (lineA X χ R j i)]
  have hyp : VI.Hyp (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF)
      (fun i j => Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF i j - Lib.Ward.tl (GchiKer χ X R).labFF i j)
      (Lib.Ward.tl (nOf X (S R)).labGF)
      (fun φ j => Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF φ j - Lib.Ward.tl (NchiKer W0 χ X R).labGF φ j)
      X := VI.hyp_of h Lib.Ward.isWt_link Lib.Ward.isWt_pt (cv_one W0 W1 H X) (vS1 W0 W1 H X) (vS2 W0 W1 H X) (vVsw W0 W1 H X)
    (sym_g hF hR) sym (c2_g hF hR)
    (C2.sub (C2.cut Lib.Torus.shiftPos_link Lib.Torus.shiftPos_link (c2_gdot hF) _) (c2_Gchi W0 W1 hM χ R)) (c2_n hF W1 hR)
    (C2.sub (C2.cut Lib.Torus.shiftPos_pt Lib.Torus.shiftPos_link (c2_ndot hF W1) _) (c2_Nchi W0 W1 hM R hχ hR0))
    (gg_g hF hR) (Lib.Ward.gg_n hF W1 hR) (gg_sub (Lib.Ward.wS_one_le _) (Lib.Ward.wS_one_le _) (DecL.gg da) (DecL.gg dc))
    (gg_sub (Lib.Ward.wS_one_le _) (Lib.Ward.wS_one_le _) (DecL.gg db) (DecL.gg dd')) (decL_sub da dc) (decL_sub db dd') hin.i1 hin.i2 hin.i3
    hin.i4 hin.i5 hin.i6
  have hL := VI.lSm_poly h Lib.Ward.isWt_link Lib.Ward.isWt_pt (gg_g hF hR) (gg_gdot hF) (Lib.Ward.gg_n hF W1 hR) (gg_ndot hF W1)
  have e := congrArg (fun x : Lib.Ward.T3 => x 2) (VI.asm hyp hL P1 P2)
  rw [VI.psi_eq W0 W1 H X (fun x => -2 * chiBr χ R 1 x) (G R) (nOf X (S R))
      (VI.cubT_sm h Lib.Ward.isWt_link hR0.le hψ1 hz1 hA hA hA lg lg lg)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt hR0.le hψ1 hz1 hA hA hA ln ln lg)]
  rw [VI.psiVar_eq W0 W1 H X (chiR χ R) (G R) (GdotKer X) (nOf X (S R)) (NdotKer X)
      (VI.cubT_sm h Lib.Ward.isWt_link hR0.le hψ2 hz2 hA hA hA ld lg lg)
      (VI.cubT_sm h Lib.Ward.isWt_link hR0.le hψ2 hz2 hA hA hA lg ld lg)
      (VI.cubT_sm h Lib.Ward.isWt_link hR0.le hψ2 hz2 hA hA hA lg lg ld)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt hR0.le hψ2 hz2 hA hA hA lnd ln lg)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt hR0.le hψ2 hz2 hA hA hA ln lnd lg)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt hR0.le hψ2 hz2 hA hA hA ln ln ld)]
  rw [VI.psiVar_eq W0 W1 H X (fun _ => 1) (G R) ((GdotKer X).cutoff linkSites linkSites (chiR χ R)) (nOf X (S R))
      ((NdotKer X).cutoff ptSites linkSites (chiR χ R)) (cubT_one_sm P1.c1) (cubT_one_sm P1.c2) (cubT_one_sm P1.c3)
      (ghT_one_sm P1.g1) (ghT_one_sm P1.g2) (ghT_one_sm P1.g3)]
  rw [VI.psiVar_eq W0 W1 H X (fun _ => 1) (G R) (GchiKer χ X R) (nOf X (S R)) (NchiKer W0 χ X R)
      (cubT_one_sm P2.c1) (cubT_one_sm P2.c2) (cubT_one_sm P2.c3)
      (ghT_one_sm P2.g1) (ghT_one_sm P2.g2) (ghT_one_sm P2.g3), VI.psiVT_one, VI.psiVT_one]
  simp only [Lib.Ward.T3.add_apply, Lib.Ward.T3.sub_apply] at e ⊢
  have hfv' : VI.FV (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF)
      (fun i j => Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF i j - Lib.Ward.tl (GchiKer χ X R).labFF i j)
      (Lib.Ward.tl (nOf X (S R)).labGF)
      (fun φ j => Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF φ j - Lib.Ward.tl (NchiKer W0 χ X R).labGF φ j)
      2 = 0 := hfv
  have hE : (VI.dL (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF) (lineE X χ R) (Lib.Ward.tl (nOf X (S R)).labGF) (lineF W0 X χ R)) 2 =
      (VI.dL (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF)
        (fun i j => Lib.Ward.tl (GdotKer X).labFF i j - (Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF i j -
          Lib.Ward.tl (GchiKer χ X R).labFF i j)) (Lib.Ward.tl (nOf X (S R)).labGF)
        (fun φ j => Lib.Ward.tl (NdotKer X).labGF φ j - (Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF φ j -
          Lib.Ward.tl (NchiKer W0 χ X R).labGF φ j))) 2 := rfl
  rw [hE]
  linarith

include W1 in
/-- **`|∂L[E,F]|` is smaller than every power of `R⁻¹`**, with a constant for all Haar charts. -/
theorem est (hMK : (MdotKer X).mul (Kker W0 X) = 0) (k : ℕ) : ∃ Ck : ℝ, ∀ H : HaarChart N, ∀ R : ℝ, 2 ≤ R →
    |(VI.dL (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF) (lineE X χ R) (Lib.Ward.tl (nOf X (S R)).labGF) (lineF W0 X χ R)) 2| ≤
      Ck * R ^ (-(k : ℝ)) := by
  obtain ⟨K0, C0, hC0, hl⟩ := lbs W1 hF
  obtain ⟨KE, CE, hCE, hE⟩ := bdE hχ W0 W1 hM (gg_gdot hF) (k + 1)
  obtain ⟨KF, CF, hCF, hFb⟩ := bdF hχ W0 W1 hM hMK (gg_ndot hF W1) (k + 1)
  obtain ⟨B, hB, hb⟩ := dL_bd (str_zero W0 W1 X) Lib.Ward.isWt_link Lib.Ward.isWt_pt (K0 + KE + KF)
  refine ⟨B * (CE + 2 * (CE * C0) + CF * C0), fun H R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨lg, ln⟩ := lb_R hF hl hR
  have oL : ∀ i : FLab N, 1 ≤ Lib.Ward.wS linkSites i := Lib.Ward.wS_one_le _
  have oP : ∀ i : GLab N, 1 ≤ Lib.Ward.wS ptSites i := Lib.Ward.wS_one_le _
  have hL0 : 0 ≤ C0 * (1 + Real.log (R / 2)) := mul_nonneg hC0 (by linarith [log_half_nonneg hR])
  have hr0 : 0 ≤ R⁻¹ ^ (k + 1) := by positivity
  have b := hb (C0 * (1 + Real.log (R / 2))) (CE * R⁻¹ ^ (k + 1)) (C0 * (1 + Real.log (R / 2)))
    (CF * R⁻¹ ^ (k + 1)) _ _ _ _ hL0 (mul_nonneg hCE hr0) hL0 (mul_nonneg hCF hr0)
    (lg.up oL oL hL0 (by omega)) ((hE R hR).up oL oL (mul_nonneg hCE hr0) (by omega)) (ln.up oP oL hL0 (by omega))
    ((hFb R hR).up oP oL (mul_nonneg hCF hr0) (by omega))
  rw [dL_vZ W0 W1 X H _ _ _ _ fun i j h => E_diag hχ hR h]
  refine (Lib.Ward.abs_le_n3 _ 2).trans (b.trans ?_)
  have hlog : 1 + Real.log (R / 2) ≤ R := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < R / 2); linarith
  have hLR : C0 * (1 + Real.log (R / 2)) ≤ C0 * R := mul_le_mul_of_nonneg_left hlog hC0
  have hrk : R⁻¹ ^ (k + 1) * R = R⁻¹ ^ k := by rw [pow_succ, mul_assoc, inv_mul_cancel₀ hR0.ne', mul_one]
  have hrk' : R⁻¹ ^ (k + 1) ≤ R⁻¹ ^ k :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by omega)
  have e : R ^ (-(k : ℝ)) = R⁻¹ ^ k := by rw [Real.rpow_neg hR0.le, Real.rpow_natCast, inv_pow]
  rw [e]
  have t1 : CE * R⁻¹ ^ (k + 1) ≤ CE * R⁻¹ ^ k := mul_le_mul_of_nonneg_left hrk' hCE
  have t2 : CE * R⁻¹ ^ (k + 1) * (C0 * (1 + Real.log (R / 2))) ≤ CE * C0 * R⁻¹ ^ k := by
    calc CE * R⁻¹ ^ (k + 1) * (C0 * (1 + Real.log (R / 2))) ≤ CE * R⁻¹ ^ (k + 1) * (C0 * R) :=
          mul_le_mul_of_nonneg_left hLR (mul_nonneg hCE hr0)
      _ = CE * C0 * (R⁻¹ ^ (k + 1) * R) := by ring
      _ = _ := by rw [hrk]
  have t3 : CF * R⁻¹ ^ (k + 1) * (C0 * (1 + Real.log (R / 2))) ≤ CF * C0 * R⁻¹ ^ k := by
    calc CF * R⁻¹ ^ (k + 1) * (C0 * (1 + Real.log (R / 2))) ≤ CF * R⁻¹ ^ (k + 1) * (C0 * R) :=
          mul_le_mul_of_nonneg_left hLR (mul_nonneg hCF hr0)
      _ = CF * C0 * (R⁻¹ ^ (k + 1) * R) := by ring
      _ = _ := by rw [hrk]
  have t4 : C0 * (1 + Real.log (R / 2)) * (CE * R⁻¹ ^ (k + 1)) ≤ CE * C0 * R⁻¹ ^ k := by
    rw [mul_comm]; exact t2
  calc B * (CE * R⁻¹ ^ (k + 1) + CE * R⁻¹ ^ (k + 1) * (C0 * (1 + Real.log (R / 2))) +
        CF * R⁻¹ ^ (k + 1) * (C0 * (1 + Real.log (R / 2))) +
        C0 * (1 + Real.log (R / 2)) * (CE * R⁻¹ ^ (k + 1)))
      ≤ B * (CE * R⁻¹ ^ k + CE * C0 * R⁻¹ ^ k + CF * C0 * R⁻¹ ^ k + CE * C0 * R⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_left (by linarith) hB
    _ = _ := by ring

end Fund

end YMFlow.M3.Proofs.Reduction
