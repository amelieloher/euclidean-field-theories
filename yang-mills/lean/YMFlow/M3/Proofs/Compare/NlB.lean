module

public import YMFlow.M3.Proofs.Compare.GrB
public import YMFlow.M3.Proofs.Compare.Dvsum

/-!
# l.compare: the bound of the derivative of `𝒱_R` (Steps 2-4, B:724-755)

`locT_or`: the local graphs (Step 3); `nlT_or`: the graphs with two vertices (Step 4).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- A bound by `R⁻¹` without logarithms. -/
theorem OR.of_inv {f : ℝ → T3} (h : ∃ A : ℝ, ∀ R : ℝ, 2 ≤ R → n3 (f R) ≤ A * R⁻¹) : OR fun R => f R 2 := by
  obtain ⟨A, h⟩ := h
  refine ⟨|A|, fun R hR => ((abs_le_n3 _ 2).trans (h R hR)).trans ?_⟩
  have hR0 : 0 < R⁻¹ := inv_pos.2 (by linarith)
  have h1 : 1 ≤ (1 + Real.log R) ^ |A| := Real.one_le_rpow (Lib.Taylor.one_le_one_add_log hR) (abs_nonneg _)
  calc A * R⁻¹ ≤ |A| * R⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self A) hR0.le
    _ ≤ |A| * R⁻¹ * (1 + Real.log R) ^ |A| := le_mul_of_one_le_right (by positivity) h1

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ) {M Mc Nk : ℝ → TKer N (Pt ℤ) JLink} {G : ℝ → TKer N JLink JLink}
  (hM : KR (finePtSites K.b) (jointLinkSites K.b) M)

include hχ hM in
/-- **The local graphs** (Step 3). -/
theorem locT_or (hG : KR (jointLinkSites K.b) (jointLinkSites K.b) G) (hN : KR (finePtSites K.b) (jointLinkSites K.b) Nk) :
    OR fun R => locT K X W0 W1 H (G R) (varG K X (M R)) (varG K X (cutM K χ R (M R))) (Nk R) (varN K W0 X (M R))
      (varN K W0 X (cutM K χ R (M R))) 2 := by
  have a1 := OR.of_inv (loc_W K X W1 H hχ hM)
  have a2 := OR.of_inv (loc_4 K X W0 hχ hM hG)
  have a3 := OR.of_inv (loc_D K X hχ hM hN)
  have a4 := OR.of_inv (loc_E K X W0 hχ hM hG)
  refine (((a1.smul (1 / 2)).add (a2.smul (1 / 4))).add ((a3.smul (-(1 / 2))).add (a4.smul (-(1 / 2))))).congr fun R _ => ?_
  unfold locT
  simp only [T3.add_apply, T3.sub_apply, T3.smul_apply]
  ring

include hχ hM in
/-- **The graphs with two vertices** (Step 4). -/
theorem nlT_or (hTV : TwoVertices.Stmt N) (hX : ‖X‖ = 1) {Fn : FnT N} {C : ℝ} {Cq A : ℕ → ℝ} (h : McOk K.b X Mc Fn C Cq A)
    (hG : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sG (G R)) fun R => R ^ (-2 : ℝ))
    (hG' : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sG (G R) - lineLead K.b X (gL K.b X) R)
      fun R => R ^ (-2 : ℝ) * R⁻¹)
    (hN : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sN (Nk R)) fun R => R ^ (-3 : ℝ))
    (hNt : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => (sN (Nk R)).adj) fun R => R ^ (-3 : ℝ))
    (hD : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sG (varG K X (M R))) fun R => R ^ (-4 : ℝ))
    (hE : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => (sN (varN K W0 X (M R))).adj) fun R => R ^ (-3 : ℝ))
    (hM1 : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sN (M R)) fun R => R ^ (-3 : ℝ))
    (hM1t : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => (sN (M R)).adj) fun R => R ^ (-3 : ℝ))
    (hMr : IsClassO X (JSpace.fineP.sites K.b) (JSpace.joint.sites K.b) (JSpace.fineP.typ K.b) (JSpace.joint.typ K.b) 0
      fun R => M R - (IzeroKer K X).mul (Mc R)) (kMr : KR (finePtSites K.b) (jointLinkSites K.b) fun R => M R - (IzeroKer K X).mul (Mc R)) :
    OR fun R => nlT K X W0 χ R (G R) (varG K X (M R)) (Nk R) (varN K W0 X (M R)) (M R) 2 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vv := vok_vP K X W0 2
  have g1 := vok_gV1 (N := N) K X
  have g2 := vok_gV2 (N := N) K X
  obtain ⟨L1, hL1, w1'⟩ := wd_bd (N := N) (b := K.b) hχ
  obtain ⟨L2, hL2, w2'⟩ := we_bd (N := N) (b := K.b) hχ
  obtain ⟨L3', hL3, t3⟩ := thOk_A (b := K.b) hχ
  have b1 := or_wt hTV hb hX vv vv (by norm_num) hL1 hD hG hG w1' fun R hR => wd_supp hχ hR
  have b2 := cubK K W0 hTV hX h hχ hG hG' hM hMr kMr
  have b3 := or_kap hTV hb hX g1 g2 (by norm_num) hL3 (vok_vD K X 0) (vok_idK hb X) hNt hM1 hN (fun R hR => kg_sN1 K (kg_at hM hR)) t3
    fun R _ => thA_bdd hχ R
  have b4 := or_wt hTV hb hX g1 g2 (by norm_num) hL2 hG hE hN w2' fun R hR => we_supp hχ hR
  have b5 := or_kap hTV hb hX (vok_gW1 K X) (vok_gW2 K X) (by norm_num) hL3 (vok_vP K X W0 1) (vok_idK hb X) hG hM1t hN
    (fun R hR => (kg_sN1 K (kg_at hM hR)).adj) t3 fun R _ => thA_bdd hχ R
  refine ((((b1.smul (-(1 / 4))).add (b2.smul (1 / 2))).add (b3.smul (-1))).add (b4.add b5)).congr fun R hR => ?_
  have kM := kg_at hM hR
  have e3 : (fun e z => lin (sG (comD K X χ R (M R))) ![e, z]) = kap (thA K.b χ R) (vD K.b X 0) idK (sN (M R)) :=
    funext fun e => funext fun z => comD_kap K X R hχ kM (vok_idK hb X) (kg_sN1 K kM) (idK_sum _) e z
  have e5 : (fun e z => lin (sN (comN K X W0 χ R (M R))).adj ![e, z]) = kap (thA K.b χ R) (vP K X W0 1) idK (sN (M R)).adj :=
    funext fun e => funext fun z => comN_kap K X W0 R hχ kM e z
  rw [← e3, ← e5]
  unfold nlT
  simp only [T3.add_apply, T3.sub_apply, T3.smul_apply]
  ring

end YMFlow.M3.Proofs.Compare
