module

public import YMFlow.M3.Proofs.Annulus.VarGrowth
public import YMFlow.Lib.Ward.RV9

/-!
# l.annulus, helper: the hypotheses `LineHyp` for the varied graphs

The weight `1`, the lines `lst b V_x 𝒢_R`, the data `FV`, `a = 2`, `κ = 2048` (`lineHyp_var`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ}

/-- **The growth of the varied line.** -/
lemma n3_Vk (hχ : IsCutoff χ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) (e f : Link ℤ) (γ ρ : LieIdx N) :
    Lib.Ward.n3 (Lib.Ward.tT (fun t => (Vk χ X R x).frame X linkSites linkSites t e f γ ρ)) ≤
      2 * (KG X * (1 + enorm4 (midpt e - midpt f)) ^ 2) +
        Lib.Ward.n3 (Lib.Ward.tT (fun t => (GchiKer χ X R).frame X linkSites linkSites t e f γ ρ)) := by
  set a := chiR χ R x - chiR χ R (midpt e - midpt f)
  have h1 : (fun t => (Vk χ X R x).frame X linkSites linkSites t e f γ ρ) = fun t =>
      a * (GdotKer X).frame X linkSites linkSites t e f γ ρ + (GchiKer χ X R).frame X linkSites linkSites t e f γ ρ :=
    funext fun t => by rw [frame_Vk]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; rfl
  have cF := fun (F : TKer N (Link ℤ) (Link ℤ)) =>
    (YMFlow.Lib.Ward.contDiff_frame (n := 2) X linkSites linkSites F e f γ ρ).contDiffAt (x := 0)
  rw [h1, Lib.Ward.tT_add (contDiffAt_const.mul (cF _)) (cF _), Lib.Ward.tT_const_mul, tT_frame_Gdot]
  refine (Lib.Ward.n3_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [Lib.Ward.n3_smul]
  have ha : |a| ≤ 2 := (abs_sub _ _).trans (by
    linarith [YMFlow.Lib.Misc.chiR_abs hχ R x, YMFlow.Lib.Misc.chiR_abs hχ R (midpt e - midpt f)])
  exact mul_le_mul ha (n3_Gdot X e.2 f.2 _ γ ρ) (Lib.Ward.n3_nonneg _) (by norm_num)

/-- **`LineGrowth` of the varied lines.** -/
lemma lineGrowth_var (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N}
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S) {FI : FGIns N}
    {Cd : ℕ → ℝ} (hb : InsBd FI Cd)
    (b : Fin 3) : ∃ K : ℝ, 0 ≤ K ∧ ∃ m : ℕ, ∀ R, 2 ≤ R → InsAgree χ X FI R → InsSupp χ X R →
      LineGrowth X (fun x => lst b (Vk χ X R x) (G R)) (K * (1 + R) ^ 2) m := by
  obtain ⟨K0, hK0, m0, hg⟩ := lineGrowth_main h
  obtain ⟨KC, hKC0, hKC⟩ := n3_frame_Gchi hχ X hb
  have hKG := KG_nonneg X
  refine ⟨K0 + 2 * KG X + KC, by positivity, m0 + 2, fun R hR hI hA x c e f γ β => ?_⟩
  have hme := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
  have hmf := YMFlow.Lib.Misc.enorm4_nonneg (midpt f)
  have hP1 : 1 ≤ 1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f) := by linarith [norm_nonneg x]
  have hR1 : 1 ≤ (1 + R) ^ 2 := one_le_pow₀ (by linarith)
  have hRR : (1 + R) ^ 1 ≤ (1 + R) ^ 2 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPm : (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ m0 ≤
      (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ (m0 + 2) := pow_le_pow_right₀ hP1 (by omega)
  have hP2 : (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ 2 ≤
      (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ (m0 + 2) := pow_le_pow_right₀ hP1 (by omega)
  have hPpos : 0 ≤ (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ m0 := by positivity
  have hP2pos : 1 ≤ (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ 2 := one_le_pow₀ hP1
  by_cases hc : c = b
  · beta_reduce
    rw [hc, lst_self]
    refine (n3_Vk hχ X R x e f γ β).trans ?_
    have hy : (1 + enorm4 (midpt e - midpt f)) ^ 2 ≤ (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ 2 := by
      have := enorm4_sub_le (midpt e) (midpt f)
      have := YMFlow.Lib.Misc.enorm4_nonneg (midpt e - midpt f)
      exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) 2
    have hG := hKC R hR hI hA e f γ β
    set P2 := (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ (m0 + 2)
    set Q := (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ 2
    have h1 : 2 * (KG X * (1 + enorm4 (midpt e - midpt f)) ^ 2) ≤ 2 * KG X * ((1 + R) ^ 2 * P2) := by
      have : (1 + enorm4 (midpt e - midpt f)) ^ 2 ≤ (1 + R) ^ 2 * P2 := by nlinarith
      nlinarith
    have h2 : KC * (1 + R) ^ 2 ≤ KC * ((1 + R) ^ 2 * P2) := by
      apply mul_le_mul_of_nonneg_left _ hKC0; nlinarith
    have h3 : 0 ≤ K0 * ((1 + R) ^ 2 * P2) := by positivity
    nlinarith
  · beta_reduce
    rw [lst_ne hc]
    refine (hg R hR x c e f γ β).trans ?_
    have hP2' : 0 ≤ (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ (m0 + 2) := by positivity
    calc K0 * (1 + R) ^ 1 * (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ m0
        ≤ K0 * (1 + R) ^ 2 * (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ (m0 + 2) := by gcongr
      _ ≤ (K0 + 2 * KG X + KC) * (1 + R) ^ 2 * (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ (m0 + 2) := by
        gcongr; linarith

/-- **The hypotheses `LineHyp` for the varied graphs** with the varied line at `b`. -/
theorem lineHyp_var (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N}
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S) {FI : FGIns N}
    (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β)) {Cd : ℕ → ℝ} (hb : InsBd FI Cd)
    (hI : ∀ R, 32 ≤ R → InsAgree χ X FI R) (hA : ∀ R, 32 ≤ R → InsSupp χ X R) (b : Fin 3) :
    ∃ FG : FGRem N, ∃ Kg : ℝ, ∃ m : ℕ,
      LineHyp χ X (fun _ _ => 1) (fun R x => lst b (Vk χ X R x) (G R)) (FV b χ X FI FG) 1 Kg m 2 2048 ∧
      (∀ R, 32 ≤ R → ∀ x c, (lst b (Vk χ X R x) (G R) c).CommColourX X) ∧
      ∀ (j : Fin 3) i i' α β, IsFundSolBound (-4) j (FG j i i' α β) := by
  obtain ⟨FG, -, -, -, ⟨-, -, -, hAg, -⟩, hCom, hFG⟩ := lineHyp_main (χ := χ) hχ h
  obtain ⟨Kg, hKg0, m, hKg⟩ := lineGrowth_var hχ h hb b
  refine ⟨FG, Kg, m, ⟨BdR.const (fun R _ => isOpen_OA _ _ R) 1, fun R _ x => by simp,
    bdT_FV hχ X hcd hb hFG b, fun R hR => agree_V hχ (hAg R hR) (hI R hR) hR b, hKg0, fun R hR => hKg R (by linarith) (hI R hR) (hA R hR), by norm_num,
    fun R hR q r n w hL => supp_var hχ (by linarith) (hA R hR) b (G R) q r n w hL⟩,
    fun R hR x c => commColourX_lst χ X R b (hCom R hR x c) x c, hFG⟩

end YMFlow.M3.Proofs.Annulus
