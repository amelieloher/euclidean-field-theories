module

public import YMFlow.M3.Proofs.Reduction.Bd
public import YMFlow.M3.Proofs.Reduction.XchO
public import YMFlow.Lib.Ward.XT1

/-!
# l.reduction, helper: growth, covariance and symmetry of the lines

`𝒢̇ = (𝒢_4 - 𝒢_2)/log 2` and `𝒩̇ = (𝒩_4 - 𝒩_2)/log 2` grow polynomially, are covariant and `𝒢̇` is symmetric; the
lines of `χ_R𝒢̇`, `χ_R𝒩̇`, `𝒢^χ`, `𝒩^χ` are covariant (`C2`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

section Fund

variable {W0 : LocalTerms N c₀ Cj₀} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
  (hF : IsFundSol W0 X G S)
include hF

theorem gdot_line :
    Lib.Ward.tl (GdotKer X).labFF = fun a b => (Real.log 2)⁻¹ • (Lib.Ward.tl (G 4).labFF a b - Lib.Ward.tl (G 2).labFF a b) := by
  have e := g_aff hF (R := 4) (by norm_num)
  have h2 : Real.log (4 / 2) = Real.log 2 := by norm_num
  funext a b
  rw [congrFun (congrFun e a) b, h2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ Lib.SUChart.log_two_pos'.ne', one_smul]

theorem ndot_line :
    Lib.Ward.tl (NdotKer X).labGF = fun a b => (Real.log 2)⁻¹ • (Lib.Ward.tl (nOf X (S 4)).labGF a b - Lib.Ward.tl (nOf X (S 2)).labGF a b) := by
  have e := n_aff hF (R := 4) (by norm_num)
  have h2 : Real.log (4 / 2) = Real.log 2 := by norm_num
  funext a b
  rw [congrFun (congrFun e a) b, h2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ Lib.SUChart.log_two_pos'.ne', one_smul]

theorem gg_gdot : Lib.Ward.GG (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) (Lib.Ward.tl (GdotKer X).labFF) := by
  rw [gdot_line hF]
  exact gg_smul (gg_sub (Lib.Ward.wS_one_le _) (Lib.Ward.wS_one_le _) (gg_g hF (by norm_num)) (gg_g hF le_rfl)) (f := fun _ _ => (Real.log 2)⁻¹)
    (inv_nonneg.2 Lib.SUChart.log_two_pos'.le) fun _ _ => (abs_of_nonneg (inv_nonneg.2 Lib.SUChart.log_two_pos'.le)).le

theorem gg_ndot (W1 : LocalTerms N c₁ Cj₁) : Lib.Ward.GG (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) (Lib.Ward.tl (NdotKer X).labGF) := by
  rw [ndot_line hF]
  exact gg_smul (gg_sub (Lib.Ward.wS_one_le _) (Lib.Ward.wS_one_le _) (Lib.Ward.gg_n hF W1 (by norm_num)) (Lib.Ward.gg_n hF W1 le_rfl)) (f := fun _ _ => (Real.log 2)⁻¹)
    (inv_nonneg.2 Lib.SUChart.log_two_pos'.le) fun _ _ => (abs_of_nonneg (inv_nonneg.2 Lib.SUChart.log_two_pos'.le)).le

theorem c2_g {R : ℝ} (hR : 2 ≤ R) : Lib.Ward.C2 X linkSites linkSites (Lib.Ward.tl (G R).labFF) := Lib.Ward.c2_of_mag (hF.1 R hR).2.2.1

theorem c2_n (W1 : LocalTerms N c₁ Cj₁) {R : ℝ} (hR : 2 ≤ R) : Lib.Ward.C2 X ptSites linkSites (Lib.Ward.tl (nOf X (S R)).labGF) :=
  Lib.Ward.c2_of_mag (Lib.Ward.isPair_fund hF W1 hR).2.2.2.2.2.1

theorem c2_gdot : Lib.Ward.C2 X linkSites linkSites (Lib.Ward.tl (GdotKer X).labFF) := by
  rw [gdot_line hF]
  exact (C2.smul (C2.sub (c2_g hF (by norm_num)) (c2_g hF le_rfl))) _

theorem c2_ndot (W1 : LocalTerms N c₁ Cj₁) : Lib.Ward.C2 X ptSites linkSites (Lib.Ward.tl (NdotKer X).labGF) := by
  rw [ndot_line hF]
  exact (C2.smul (C2.sub (c2_n hF W1 (by norm_num)) (c2_n hF W1 le_rfl))) _

theorem sym_g {R : ℝ} (hR : 2 ≤ R) (i j : FLab N) : Lib.Ward.tl (G R).labFF i j = Lib.Ward.tl (G R).labFF j i := Lib.Ward.T3.ext fun n => by
  show G R n i.1 j.1 i.2 j.2 = G R n j.1 i.1 j.2 i.2
  rw [(hF.1 R hR).1 n i.1 j.1]; rfl

theorem sym_gdot (i j : FLab N) : Lib.Ward.tl (GdotKer X).labFF i j = Lib.Ward.tl (GdotKer X).labFF j i := by
  rw [gdot_line hF]
  show (Real.log 2)⁻¹ • (Lib.Ward.tl (G 4).labFF i j - Lib.Ward.tl (G 2).labFF i j) =
    (Real.log 2)⁻¹ • (Lib.Ward.tl (G 4).labFF j i - Lib.Ward.tl (G 2).labFF j i)
  rw [sym_g hF (by norm_num) i j, sym_g hF le_rfl i j]

end Fund

section Cov

variable (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N)

include W0 W1 in
theorem c2_D : Lib.Ward.C2 X linkSites ptSites (Lib.Ward.tl (Dker0 X).lab) := by
  rw [← Lib.Ward.vD_eq W0 W1 X]; exact (cv_zero W0 W1 X).D

include W1 in
theorem c2_K : Lib.Ward.C2 X linkSites linkSites (Lib.Ward.tl (Kker W0 X).lab) := by
  rw [← vK_eq W0 W1 X]; exact (cv_zero W0 W1 X).K

variable {X} (hM : (MdotKer X).PairSymm X ptSites linkSites) (χ : ℝ → ℝ) (R : ℝ)
include hM

theorem c2_Mc : Lib.Ward.C2 X ptSites linkSites (Lib.Ward.tl (Mc X χ R).lab) :=
  C2.cut Lib.Torus.shiftPos_pt Lib.Torus.shiftPos_link (Lib.Ward.c2_of_mag hM.1) _

include W0 W1 in
theorem c2_A : Lib.Ward.C2 X linkSites linkSites (lineA X χ R) :=
  C2.sub (C2.mm bijP (c2_D W0 W1 X) (c2_Mc hM χ R) (sm_of_nn (nn_D X _)))
    (C2.cut Lib.Torus.shiftPos_link Lib.Torus.shiftPos_link (C2.mm bijP (c2_D W0 W1 X) (Lib.Ward.c2_of_mag hM.1) (sm_of_nn (nn_D X _))) _)

include W0 W1 in
theorem c2_Gchi : Lib.Ward.C2 X linkSites linkSites (Lib.Ward.tl (GchiKer χ X R).labFF) := by
  rw [line_Gchi]
  exact C2.add (c2_A W0 W1 hM χ R) (Lib.Ward.C2.swap (c2_A W0 W1 hM χ R))

include W1 in
theorem c2_Nchi {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hR : 0 < R) : Lib.Ward.C2 X ptSites linkSites (Lib.Ward.tl (NchiKer W0 χ X R).labGF) := by
  rw [line_Nchi W0 R (nnMcK W0 W1 hM R hχ hR)]
  exact C2.neg (C2.mm bijL (c2_Mc hM χ R) (c2_K W0 W1 X) (sm_of_nn (nnMcK W0 W1 hM R hχ hR)))

end Cov

end YMFlow.M3.Proofs.Reduction
