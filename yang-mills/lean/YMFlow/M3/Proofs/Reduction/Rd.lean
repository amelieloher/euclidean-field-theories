module

public import YMFlow.M3.Proofs.Reduction.Hi
public import YMFlow.M3.Proofs.Reduction.Asb
public import YMFlow.M3.Proofs.Reduction.Dv

/-!
# l.reduction, helper: the lines for one `R`, and the absolute convergence of (e.reduction)

One exponent and one constant bound `𝒢_2`, `𝒢̇`, `𝒩_2`, `𝒩̇` (`lbs`), hence `𝒢_R`, `𝒩_R` up to `1 + log(R/2)`
(`lb_R`); the four sums of (e.reduction) converge absolutely (`part1`): the weights `-2χ^{⟨1⟩}_R` and `χ_R` have
compact support, the variations `χ_R𝒢̇`, `χ_R𝒩̇`, `𝒢^χ`, `𝒩^χ` decay faster than every power.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem lb_of_gg {α β : Type} {w : α → ℝ} {u : β → ℝ} {L : α → β → Lib.Ward.T3} (h : Lib.Ward.GG w u L) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ LB w u K C L := h

section Fund

variable {W0 : LocalTerms N c₀ Cj₀} (W1 : LocalTerms N c₁ Cj₁) {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S)
include hF

include W1 in
/-- One exponent and one constant for `𝒢_2`, `𝒢̇`, `𝒩_2`, `𝒩̇`. -/
theorem lbs : ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ LB (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) K C (Lib.Ward.tl (G 2).labFF) ∧
    LB (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) K C (Lib.Ward.tl (GdotKer X).labFF) ∧
    LB (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) K C (Lib.Ward.tl (nOf X (S 2)).labGF) ∧
    LB (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) K C (Lib.Ward.tl (NdotKer X).labGF) := by
  obtain ⟨K1, C1, h1, l1⟩ := lb_of_gg (gg_g hF le_rfl)
  obtain ⟨K2, C2, h2, l2⟩ := lb_of_gg (gg_gdot hF)
  obtain ⟨K3, C3, h3, l3⟩ := lb_of_gg (Lib.Ward.gg_n hF W1 le_rfl)
  obtain ⟨K4, C4, h4, l4⟩ := lb_of_gg (gg_ndot hF W1)
  have oL : ∀ i : FLab N, 1 ≤ Lib.Ward.wS linkSites i := Lib.Ward.wS_one_le _
  have oP : ∀ i : GLab N, 1 ≤ Lib.Ward.wS ptSites i := Lib.Ward.wS_one_le _
  have nL : ∀ i : FLab N, 0 ≤ Lib.Ward.wS linkSites i := fun i => zero_le_one.trans (oL i)
  have nP : ∀ i : GLab N, 0 ≤ Lib.Ward.wS ptSites i := fun i => zero_le_one.trans (oP i)
  refine ⟨K1 + K2 + K3 + K4, C1 + C2 + C3 + C4, by positivity, ?_, ?_, ?_, ?_⟩
  · exact (l1.up oL oL h1 (by omega)).mono (by linarith) nL nL
  · exact (l2.up oL oL h2 (by omega)).mono (by linarith) nL nL
  · exact (l3.up oP oL h3 (by omega)).mono (by linarith) nP nL
  · exact (l4.up oP oL h4 (by omega)).mono (by linarith) nP nL

omit hF in
theorem log_half_nonneg {R : ℝ} (hR : 2 ≤ R) : 0 ≤ Real.log (R / 2) :=
  Real.log_nonneg (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith)

/-- `𝒢_R`, `𝒩_R` are bounded by `C(1 + log(R/2))`. -/
theorem lb_R {K : ℕ} {C : ℝ} (hl : LB (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) K C (Lib.Ward.tl (G 2).labFF) ∧
    LB (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) K C (Lib.Ward.tl (GdotKer X).labFF) ∧
    LB (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) K C (Lib.Ward.tl (nOf X (S 2)).labGF) ∧
    LB (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) K C (Lib.Ward.tl (NdotKer X).labGF)) {R : ℝ} (hR : 2 ≤ R) :
    LB (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) K (C * (1 + Real.log (R / 2))) (Lib.Ward.tl (G R).labFF) ∧
    LB (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) K (C * (1 + Real.log (R / 2))) (Lib.Ward.tl (nOf X (S R)).labGF) := by
  have e := abs_of_nonneg (log_half_nonneg hR)
  refine ⟨?_, ?_⟩
  · have := hl.1.aff hl.2.1 (Real.log (R / 2))
    rw [e] at this; rw [g_aff hF hR]; exact this
  · have := hl.2.2.1.aff hl.2.2.2 (Real.log (R / 2))
    rw [e] at this; rw [n_aff hF hR]; exact this

section P1

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hM : (MdotKer X).PairSymm X ptSites linkSites)
include hχ W1 hM

/-- **The sums of (e.reduction) converge absolutely.** -/
theorem part1 {R : ℝ} (hR : 2 ≤ R) :
    (oneLatticePhi W0 X).PsiAbsConv (fun x => -2 * chiBr χ R 1 x) (G R).labFF (nOf X (S R)).labGF ∧
    (oneLatticePhi W0 X).PsiVarAbsConv (chiR χ R) (G R).labFF (nOf X (S R)).labGF (GdotKer X).labFF
      (NdotKer X).labGF ∧
    (oneLatticePhi W0 X).PsiVarAbsConv (fun _ => 1) (G R).labFF (nOf X (S R)).labGF
      ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF
      ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF ∧
    (oneLatticePhi W0 X).PsiVarAbsConv (fun _ => 1) (G R).labFF (nOf X (S R)).labGF (GchiKer χ X R).labFF
      (NchiKer W0 χ X R).labGF := by
  have hR0 : 0 < R := by linarith
  obtain ⟨K, C, hC, hl⟩ := lbs W1 hF
  obtain ⟨lg, ln⟩ := lb_R hF hl hR
  have hl1 : 1 ≤ 1 + Real.log (R / 2) := by linarith [log_half_nonneg hR]
  have hA : 0 ≤ C * (1 + Real.log (R / 2)) := mul_nonneg hC (by linarith)
  have nL : ∀ i : FLab N, 0 ≤ Lib.Ward.wS linkSites i := fun i => zero_le_one.trans (Lib.Ward.wS_one_le _ i)
  have nP : ∀ i : GLab N, 0 ≤ Lib.Ward.wS ptSites i := fun i => zero_le_one.trans (Lib.Ward.wS_one_le _ i)
  have ld := hl.2.1.mono (le_mul_of_one_le_right hC hl1) nL nL
  have lnd := hl.2.2.2.mono (le_mul_of_one_le_right hC hl1) nP nL
  have h := str_zero W0 W1 X
  obtain ⟨B0, hB0, hb⟩ := chiBr_bd hχ
  have hψ1 : ∀ x, |(-2 * chiBr χ R 1 x)| ≤ 2 * B0 := fun x => by
    rw [abs_mul, abs_neg, abs_two]; exact mul_le_mul_of_nonneg_left (hb R hR0 x).1 zero_le_two
  have hz1 : ∀ x, 2 * R < enorm4 x → -2 * chiBr χ R 1 x = 0 := fun x hx => by rw [(hb R hR0 x).2 hx, mul_zero]
  have hψ2 : ∀ x, |chiR χ R x| ≤ 1 := Lib.Misc.chiR_abs hχ R
  have hz2 : ∀ x, 2 * R < enorm4 x → chiR χ R x = 0 := fun x hx => Lib.Misc.chiR_zero hχ hR0 hx.le
  refine ⟨psiAbs_of (VI.cubT_sm h Lib.Ward.isWt_link hR0.le hψ1 hz1 hA hA hA lg lg lg)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt hR0.le hψ1 hz1 hA hA hA ln ln lg),
    psiVarAbs_of (VI.cubT_sm h Lib.Ward.isWt_link hR0.le hψ2 hz2 hA hA hA ld lg lg)
      (VI.cubT_sm h Lib.Ward.isWt_link hR0.le hψ2 hz2 hA hA hA lg ld lg)
      (VI.cubT_sm h Lib.Ward.isWt_link hR0.le hψ2 hz2 hA hA hA lg lg ld)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt hR0.le hψ2 hz2 hA hA hA lnd ln lg)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt hR0.le hψ2 hz2 hA hA hA ln lnd lg)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt hR0.le hψ2 hz2 hA hA hA ln ln ld), ?_, ?_⟩
  · have da : Lib.Ward.DecL (fun p : FLab N => midpt p.1) (fun p : FLab N => midpt p.1)
        (Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF) := decL_cut hχ R (gg_gdot hF) hR0
    have db : Lib.Ward.DecL (fun p : GLab N => ptR p.1) (fun p : FLab N => midpt p.1)
        (Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF) := decL_cut hχ R (gg_ndot hF W1) hR0
    have P : VI.PsiSm (Lib.Ward.vZ W0 W1 X) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF)
        (Lib.Ward.tl (nOf X (S R)).labGF) (Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF) :=
      VI.psiSm_dec h Lib.Ward.isWt_link Lib.Ward.isWt_pt (vZ_S1 W0 W1 X) (vZ_S2 W0 W1 X) (gg_g hF hR) (Lib.Ward.gg_n hF W1 hR) da db
    exact psiVarAbs_of ((Sm.congr' P.c1) fun p => (one_smul ℝ _).symm) ((Sm.congr' P.c2) fun p => (one_smul ℝ _).symm)
      ((Sm.congr' P.c3) fun p => (one_smul ℝ _).symm) ((Sm.congr' P.g1) fun p => (one_smul ℝ _).symm)
      ((Sm.congr' P.g2) fun p => (one_smul ℝ _).symm) ((Sm.congr' P.g3) fun p => (one_smul ℝ _).symm)
  · have P : VI.PsiSm (Lib.Ward.vZ W0 W1 X) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (GchiKer χ X R).labFF)
        (Lib.Ward.tl (nOf X (S R)).labGF) (Lib.Ward.tl (NchiKer W0 χ X R).labGF) :=
      VI.psiSm_dec h Lib.Ward.isWt_link Lib.Ward.isWt_pt (vZ_S1 W0 W1 X) (vZ_S2 W0 W1 X) (gg_g hF hR) (Lib.Ward.gg_n hF W1 hR)
        (decGchi W0 W1 hM R hχ hR0) (decNchi W0 W1 hM R hχ hR0)
    exact psiVarAbs_of ((Sm.congr' P.c1) fun p => (one_smul ℝ _).symm) ((Sm.congr' P.c2) fun p => (one_smul ℝ _).symm)
      ((Sm.congr' P.c3) fun p => (one_smul ℝ _).symm) ((Sm.congr' P.g1) fun p => (one_smul ℝ _).symm)
      ((Sm.congr' P.g2) fun p => (one_smul ℝ _).symm) ((Sm.congr' P.g3) fun p => (one_smul ℝ _).symm)

end P1

end Fund

end YMFlow.M3.Proofs.Reduction
