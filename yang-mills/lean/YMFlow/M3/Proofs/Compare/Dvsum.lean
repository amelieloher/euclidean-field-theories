module

public import YMFlow.M3.Proofs.Compare.Dvid

/-!
# l.compare: the sum for the derivative of `𝒱_R` (Step 4, B:732-747)
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- The local graphs: the differences of the variation and of the cut variation. -/
@[expose] def locT (G D Dc : TKer N JLink JLink) (Nk E Ec : TKer N (Pt ℤ) JLink) : T3 :=
  (1 / 2 : ℝ) • (CG K.b 0 w1 (QW K X W1 H D) - CG K.b 0 w1 (QW K X W1 H Dc)) +
    (1 / 4 : ℝ) • (CG K.b 0 w1 (Q4 K X W0 D G) - CG K.b 0 w1 (Q4 K X W0 Dc G)) -
    (1 / 2 : ℝ) • (CG K.b 2 w1 (QD K X Nk D) - CG K.b 2 w1 (QD K X Nk Dc)) -
    (1 / 2 : ℝ) • (CG K.b 2 w1 (QD K X E G) - CG K.b 2 w1 (QD K X Ec G))

/-- The graphs with a difference of weights or with a commutator line. -/
@[expose] def nlT (χ : ℝ → ℝ) (R : ℝ) (G D : TKer N JLink JLink) (Nk E : TKer N (Pt ℤ) JLink) (M : TKer N (Pt ℤ) JLink) : T3 :=
  (-(1 / 4 : ℝ)) • CG K.b (.inl 0) (wD K.b (chiR χ R)) (fun s => V22 (vP K X W0 2) (vP K X W0 2) s * L3 (sG D) (sG G) (sG G) s) +
    (1 / 2 : ℝ) • CG K.b (.inl 1) w1 (T2 (vP K X W0 2) (vP K X W0 2) (fun e z => lin (sG (comD K X χ R M)) ![e, z]) (sG G) (sG G)) -
    CG K.b (.inl 1) w1 (T2 (gV1 K.b X) (gV2 K.b X) (fun e z => lin (sG (comD K X χ R M)) ![e, z]) (sN Nk).adj (sN Nk)) +
    CG K.b (.inl 0) (wE K.b (chiR χ R)) (fun s => V22 (gV1 K.b X) (gV2 K.b X) s * L3 (sG G) (sN E).adj (sN Nk) s) +
    CG K.b (.inl 1) w1 (T2 (gW1 K.b X) (gW2 K.b X) (fun e z => lin (sN (comN K X W0 χ R M)).adj ![e, z]) (sG G) (sN Nk))

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ) {M : ℝ → TKer N (Pt ℤ) JLink} (hM : KR (finePtSites K.b) (jointLinkSites K.b) M) {R : ℝ} (hR : 2 ≤ R)
  {G : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink}
  (hG : KJ K.b (fun _ : Unit => 1) fun _ => G) (hN : KP K.b (fun _ : Unit => 1) fun _ => Nk)
  (cG : Cv X (jointSiteSites K.b) (lin (sG G))) (cN : Cv X (jointSiteSites K.b) (lin (sN Nk)))
  (cD : Cv X (jointSiteSites K.b) (lin (sG (varG K X (M R))))) (cE : Cv X (jointSiteSites K.b) (lin (sN (varN K W0 X (M R)))))
  (sGa : G.adj = G) (cM : (M R).CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))

include hχ hM hR cE cM in
theorem cv_varN_cut : Cv X (jointSiteSites K.b) (lin (sN (varN K W0 X (cutM K χ R (M R))))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h := (cv_wt hb (chiR χ R) (cv_adj cE)).sub (cv_comN K X W0 hχ hM hR cM)
  have e : Cv X (jointSiteSites K.b) (lin (sN (varN K W0 X (cutM K χ R (M R)))).adj) := by
    refine Eq.mp (congrArg (Cv X (jointSiteSites K.b)) (funext fun s => ?_)) h
    conv_rhs => rw [← vec2 s, lin_varN_cut]
    rw [vec2 s]
  exact cv_adj e

include hχ hM hR hG hN cG cN cD cE sGa cM in
/-- **The derivative of `𝒱_R`.** -/
theorem dv_id (hw : WardAbsConv (jointSpace K W0 X W1 H) G.lab Nk.lab) (n : Fin 3) :
    dF K X W0 W1 H G (varG K X (M R)) Nk (varN K W0 X (M R)) (chiR χ R) n -
        (jointSpace K W0 X W1 H).functionalVar G.lab Nk.lab (varG K X (cutM K χ R (M R))).lab (varN K W0 X (cutM K χ R (M R))).lab n =
      (locT K X W0 W1 H G (varG K X (M R)) (varG K X (cutM K χ R (M R))) Nk (varN K W0 X (M R)) (varN K W0 X (cutM K χ R (M R))) +
        nlT K X W0 χ R G (varG K X (M R)) Nk (varN K W0 X (M R)) (M R)) n := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vv := vok_vP K X W0 2
  have g1 := vok_gV1 (N := N) K X
  have g2 := vok_gV2 (N := N) K X
  have kG := kg_sG K hG fun _ => zero_le_one
  have kN := kg_sN1 K hN
  have hD := kg_at (kr_varG K X hM) hR
  have hE := kg_at (kr_varN K X W0 hM) hR
  have kD := kg_sG K hD fun _ => zero_le_one
  have kE := kg_sN1 K hE
  have hDc := kg_at (kr_varG K X (kr_cutM K hχ hM)) hR
  have hEc := kg_at (kr_varN K X W0 (kr_cutM K hχ hM)) hR
  obtain ⟨s1, e1⟩ := dline_D K X hχ hM hR vv vv kG kG (.inl 0)
  obtain ⟨s2, e2⟩ := dline_D K X hχ hM hR g1 g2 kN.adj kN (.inl 0)
  obtain ⟨s3, e3⟩ := dline_E K X W0 hχ hM hR g1 g2 kG kN (.inr 1)
  rw [cub_kap K X W0 hχ hM hR hG cG sGa cM] at e1
  rw [gh_kap K X hχ hM hR hN cN cM] at e2
  rw [gh_F K X W0 hχ hM hR hG hN cG cN cM, two_move_w hb g1 g2 kG kE.adj kN 1 (wL1_ok (N := N) hχ hR).1 (wL1_ok hχ hR).2 (winv_wL1 hb _) cG
    (cv_adj cE) cN (.inr 1) (.inl 0)] at e3
  have hv := fvar_conv K X W0 W1 H hG hN hw hDc hEc (by rw [varG_adj, sGa]; exact s1) (by rw [varG_adj]; exact s2) s3 n
  rw [varG_adj, sGa, e1, e2, e3, qd_move K X hG cG hEc (cv_varN_cut K X W0 hχ hM hR cE cM)] at hv
  have w1' := CG_sub_w (smC_w hb vv vv kD kG kG 0 (wC_ok (N := N) hχ hR).1 (wC_ok hχ hR).2 (.inl 0))
    (smC_w hb vv vv kD kG kG 0 (wL_ok (N := N) hχ hR).1 (wL_ok hχ hR).2 (.inl 0))
  have w2' := CG_sub_w (smC_w hb g1 g2 kG kE.adj kN 0 (wL_ok (N := N) hχ hR).1 (wL_ok hχ hR).2 (.inl 0))
    (smC_w hb g1 g2 kG kE.adj kN 1 (wL1_ok (N := N) hχ hR).1 (wL1_ok hχ hR).2 (.inl 0))
  rw [hv, ← T3.sub_apply]
  refine congrArg (fun a : T3 => a n) ?_
  have w1c : CG K.b (.inl 0) (wD K.b (chiR χ R)) (fun s => V22 (vP K X W0 2) (vP K X W0 2) s * L3 (sG (varG K X (M R))) (sG G) (sG G) s) =
    Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG (varG K X (M R))) (sG G) (sG G) -
      Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wL K.b (chiR χ R)) (sG (varG K X (M R))) (sG G) (sG G) := w1'
  have w2c : CG K.b (.inl 0) (wE K.b (chiR χ R)) (fun s => V22 (gV1 K.b X) (gV2 K.b X) s * L3 (sG G) (sN (varN K W0 X (M R))).adj (sN Nk) s) =
    Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b (chiR χ R)) (sG G) (sN (varN K W0 X (M R))).adj (sN Nk) -
      Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL1 K.b (chiR χ R)) (sG G) (sN (varN K W0 X (M R))).adj (sN Nk) := w2'
  unfold dF locT nlT
  rw [cub_sum K X W0 hχ hR hG hD cG cD, gh_E K X hχ hR hG hN hE cG cN cE sGa, q4_symm K X W0 hG cG hD cD, w1c, w2c]
  module

end YMFlow.M3.Proofs.Compare
