module

public import YMFlow.M3.Proofs.Compare.Loc1
public import YMFlow.Lib.Resolvent.RX3
public import YMFlow.Lib.Ward.RAG1

/-!
# l.compare: the lines of the local terms are far

`varG ℳ - varG(χ_Rℳ) = -𝒟(ℳ - χ_Rℳ) - (𝒟(ℳ - χ_Rℳ))*` and `varN ℳ - varN(χ_Rℳ) = (ℳ - χ_Rℳ)𝒦` are far
(`far_varG`, `far_varN`): `𝒟`, `𝒦` decay exponentially and `ℳ - χ_Rℳ` vanishes below `R`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

section Gen

variable {S S' S'' : Type} {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''}

theorem FarR.add {F G : ℝ → TKer N S S'} (hF : FarR dS dS' F) (hG : FarR dS dS' G) : FarR dS dS' fun R => F R + G R := by
  obtain ⟨c, hc, C, k, hC, K, hF⟩ := hF
  obtain ⟨c', hc', C', k', hC', K', hG⟩ := hG
  refine ⟨min c c', lt_min hc hc', C + C', max k k', by positivity, K + K', fun R hR n s s' α β => ?_⟩
  set Y := 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')
  set m := max 0 (R - enorm4 (dS.pos s - dS'.pos s'))
  have hm : 0 ≤ m := le_max_left _ _
  have hY : 1 ≤ Y := by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s), YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos s')]
  have hR1 : 1 ≤ R := by linarith
  have h1 : R ^ k ≤ R ^ max k k' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have h2 : R ^ k' ≤ R ^ max k k' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_right _ _)
  have h3 : Y ^ K ≤ Y ^ (K + K') := pow_le_pow_right₀ hY (by omega)
  have h4 : Y ^ K' ≤ Y ^ (K + K') := pow_le_pow_right₀ hY (by omega)
  have e1 : Real.exp (-(c * m)) ≤ Real.exp (-(min c c' * m)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hm))
  have e2 : Real.exp (-(c' * m)) ≤ Real.exp (-(min c c' * m)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hm))
  have hR0 : 0 ≤ R ^ max k k' := Real.rpow_nonneg (by linarith) _
  show |F R n s s' α β + G R n s s' α β| ≤ _
  refine (abs_add_le _ _).trans ?_
  have a1 := (hF R hR n s s' α β).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h3 (by positivity)
    (by positivity)) e1 (Real.exp_pos _).le (by positivity))
  have a2 := (hG R hR n s s' α β).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 hC') h4 (by positivity)
    (by positivity)) e2 (Real.exp_pos _).le (by positivity))
  nlinarith

theorem FarR.neg {F : ℝ → TKer N S S'} (hF : FarR dS dS' F) : FarR dS dS' fun R => -F R := by
  obtain ⟨c, hc, C, k, hC, K, hF⟩ := hF
  refine ⟨c, hc, C, k, hC, K, fun R hR n s s' α β => ?_⟩
  show |-F R n s s' α β| ≤ _
  rw [abs_neg]
  exact hF R hR n s s' α β

theorem CutR.adj {G : ℝ → TKer N S S'} (h : CutR dS dS' G) : CutR dS' dS fun R => (G R).adj := by
  obtain ⟨C, k, hC, K, h⟩ := h
  refine ⟨C, k, hC, K, fun R hR n s' s α β => ?_⟩
  obtain ⟨h1, h2⟩ := h R hR n s s' β α
  refine ⟨h1.trans (le_of_eq (by rw [add_right_comm])), fun hs => h2 ?_⟩
  rwa [YMFlow.Lib.Misc.enorm4_sub_comm]

/-- **A bound of the products of the entries** of an exponentially decaying kernel and a kernel of polynomial growth. -/
theorem sbnd_kr_bd (hF : SOk dS') (hE : FinCell dS') {F : TKer N S S'} (hD : SBnd dS dS' F) {G : TKer N S' S''}
    {C k : ℝ} (hC : 0 ≤ C) {K : ℕ} (hG : ∀ n s' s'' α β, |G n s' s'' α β| ≤ C * k * (1 + enorm4 (dS'.pos s') + enorm4 (dS''.pos s'')) ^ K)
    (hk : 0 ≤ k) (s : S) (s'' : S'') : ∃ E : ℝ, 0 ≤ E ∧ ∃ g : S' → ℝ, (∀ s', 0 ≤ g s') ∧ Summable g ∧
      ∀ (a b : Fin 3) (s' : S') (α γ β : LieIdx N), |F a s s' α γ| * |G b s' s'' γ β| ≤ E * g s' := by
  obtain ⟨c, hc, CF, hCF, KF, hFb⟩ := hD
  obtain ⟨A₁, hA₁, hA₁b⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, 0 ≤ d → (1 + d) ^ (KF + K) * Real.exp (-(c * d)) ≤ A * Real.exp (-(c / 2 * d)) :=
    ⟨_, YMFlow.Lib.Series.powA_nonneg (KF + K) hc, fun _ hd => YMFlow.Lib.Series.pow_exp_le (KF + K) hc hd⟩
  set Y := 1 + enorm4 (dS.pos s) + enorm4 (dS''.pos s'')
  have hY : 1 ≤ Y := by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s), YMFlow.Lib.Misc.enorm4_nonneg (dS''.pos s'')]
  refine ⟨2 ^ KF * CF * C * k * A₁ * Y ^ (KF + K), by positivity,
    fun s' => Real.exp (-(c / 2 * enorm4 (dS'.pos s' - dS.pos s))), fun _ => (Real.exp_pos _).le,
    summable_sites hF hE (show 0 < c / 2 by positivity) (dS.pos s), fun a b s' α γ β => ?_⟩
  have h1 := hFb a s s' α γ
  have h2 := hG b s' s'' γ β
  set d := enorm4 (dS.pos s - dS'.pos s')
  have hd0 : 0 ≤ d := YMFlow.Lib.Misc.enorm4_nonneg _
  have t2 : enorm4 (dS'.pos s' - dS.pos s) = d := YMFlow.Lib.Misc.enorm4_sub_comm _ _
  have t3 := enorm4_tri (dS'.pos s') (dS.pos s) 0
  simp only [sub_zero] at t3
  rw [t2] at t3
  have e0 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s)
  have e1 := YMFlow.Lib.Misc.enorm4_nonneg (dS''.pos s'')
  have e2 := YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos s')
  have hYe : Y = 1 + enorm4 (dS.pos s) + enorm4 (dS''.pos s'') := rfl
  have hYd := mul_le_mul_of_nonneg_right hY hd0
  have hp1 : (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ KF ≤ 2 ^ KF * Y ^ KF * (1 + d) ^ KF := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have hp2 : (1 + enorm4 (dS'.pos s') + enorm4 (dS''.pos s'')) ^ K ≤ Y ^ K * (1 + d) ^ K := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have hA := hA₁b d hd0
  show _ ≤ _ * Real.exp (-(c / 2 * enorm4 (dS'.pos s' - dS.pos s)))
  rw [t2]
  calc |F a s s' α γ| * |G b s' s'' γ β|
      ≤ (CF * (2 ^ KF * Y ^ KF * (1 + d) ^ KF) * Real.exp (-(c * d))) * (C * k * (Y ^ K * (1 + d) ^ K)) := by
        refine mul_le_mul (h1.trans ?_) (h2.trans ?_) (abs_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hCF) (Real.exp_pos _).le
        · exact mul_le_mul_of_nonneg_left hp2 (mul_nonneg hC hk)
    _ = 2 ^ KF * CF * C * k * Y ^ (KF + K) * ((1 + d) ^ (KF + K) * Real.exp (-(c * d))) := by
        rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ KF * CF * C * k * Y ^ (KF + K) * (A₁ * Real.exp (-(c / 2 * d))) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = _ := by ring

theorem mulSummable_of_bd {F : TKer N S S'} {G : TKer N S' S''}
    (h : ∀ s s'', ∃ E : ℝ, 0 ≤ E ∧ ∃ g : S' → ℝ, (∀ s', 0 ≤ g s') ∧ Summable g ∧
      ∀ (a b : Fin 3) (s' : S') (α γ β : LieIdx N), |F a s s' α γ| * |G b s' s'' γ β| ≤ E * g s') :
    F.MulSummable G := fun a b s s'' α β => by
  obtain ⟨E, hE, g, hg0, hg, hb⟩ := h s s''
  have hγ : ∀ γ : LieIdx N, Summable fun s' => F a s s' α γ * G b s' s'' γ β := fun γ =>
    Summable.of_norm_bounded (hg.mul_left E) fun s' => by
      rw [Real.norm_eq_abs, abs_mul]; exact hb a b s' α γ β
  refine (summable_sum (s := Finset.univ) fun γ _ => hγ γ).congr fun s' => ?_
  rw [Matrix.mul_apply]

/-- **Products of an exponentially decaying kernel with a family of polynomial growth converge.** -/
theorem mulSummable_sbnd_kr (hF : SOk dS') (hE : FinCell dS') {F : TKer N S S'} (hD : SBnd dS dS' F)
    {G : ℝ → TKer N S' S''} (hG : KR dS' dS'' G) {R : ℝ} (hR : 2 ≤ R) : F.MulSummable (G R) := by
  obtain ⟨C, k, hC, K, hG⟩ := hG
  exact mulSummable_of_bd fun s s'' => sbnd_kr_bd hF hE hD hC (k := R ^ k) (fun n s' s'' α β => hG R hR n s' s'' α β)
    (Real.rpow_nonneg (by linarith) _) s s''

theorem mulSummable_adj {F : TKer N S S'} {G : TKer N S' S''} (h : G.adj.MulSummable F.adj) : F.MulSummable G :=
  fun a b s s'' α β => (h b a s'' s β α).congr fun s' => by
    show (Matrix.transpose (G b s' s'') * Matrix.transpose (F a s s')) β α = (F a s s' * G b s' s'') α β
    rw [← Matrix.transpose_mul, Matrix.transpose_apply]

end Gen

section Joint

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The exponential decay of `𝒟` on the joint space. -/
theorem bnd_Dj : Bnd (jointLinkSites K.b) (finePtSites K.b) (jointDker K.b X (l := 0) ![]) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨c, hc, C, hC, k, hV⟩ := (vok_jointDVert hb X 0).dec_unif (sok_jointSite hb) (finCell_jointSite hb)
  refine ⟨c, hc, C, hC, k, fun p q => ?_⟩
  have h1 := hV () ![.inl p.1, .inr q.1] ![p.2, q.2] 0 1
  have e : (fun r => ((![.inl p.1, .inr q.1] : Fin 2 → JSite) r, (![p.2, q.2] : Fin 2 → LieIdx N) r)) =
      (Fin.cons (.inl p.1, p.2) (Fin.cons (.inr q.1, q.2) fun r : Fin 0 =>
        ((.inl ((![] : Fin 0 → JLab N) r).1 : JSite), ((![] : Fin 0 → JLab N) r).2)) : Fin (0 + 2) → JSlot N) := by
    funext r; fin_cases r <;> rfl
  have e2 : T3.mk (jointDVert K.b X (Fin.cons (.inl p.1, p.2) (Fin.cons (.inr q.1, q.2) fun r : Fin 0 =>
        ((.inl ((![] : Fin 0 → JLab N) r).1 : JSite), ((![] : Fin 0 → JLab N) r).2)))) =
      tl (jointDker K.b X (l := 0) ![]).lab p q := by
    refine T3.ext fun n => ?_
    rw [T3.mk_apply, jointDVert_cons X p.1 q.1 p.2 q.2 ![] n]
    rfl
  rw [e, e2, YMFlow.Lib.Misc.enorm4_sub_comm] at h1
  exact h1

theorem varG_eq (M : TKer N (Pt ℤ) JLink) :
    varG K X M = -((jointDker K.b X (l := 0) ![]).mul M) - ((jointDker K.b X (l := 0) ![]).mul M).adj := by
  rw [varG, YMFlow.Lib.SUChart.adj_mul_Kernels]

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ) {M : ℝ → TKer N (Pt ℤ) JLink} (hM : KR (finePtSites K.b) (jointLinkSites K.b) M)

include hχ hM

/-- **The lines `varG ℳ - varG(χ_Rℳ)` are far.** -/
theorem far_varG : FarR (jointLinkSites K.b) (jointLinkSites K.b) fun R => varG K X (M R) - varG K X (cutM K χ R (M R)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set D := jointDker K.b X (l := 0) ![]
  have hD : SBnd (jointLinkSites K.b) (finePtSites K.b) D := sbnd_of_bnd (bnd_Dj K X)
  have hMc : KR (finePtSites K.b) (jointLinkSites K.b) fun R => cutM K χ R (M R) :=
    hM.cutoff (fun R => chiR χ R) fun R y => YMFlow.Lib.Misc.chiR_abs hχ R y
  have hf := far_mul (sok_finePts hb) (finCell_finePt hb) hD (cutR_sub hχ hM)
  have e : ∀ R, 2 ≤ R → varG K X (M R) - varG K X (cutM K χ R (M R)) =
      -(D.mul (M R - cutM K χ R (M R))) - (D.mul (M R - cutM K χ R (M R))).adj := fun R hR => by
    rw [varG_eq, varG_eq, YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (mulSummable_sbnd_kr (sok_finePts hb) (finCell_finePt hb) hD hM hR)
      (mulSummable_sbnd_kr (sok_finePts hb) (finCell_finePt hb) hD hMc hR), YMFlow.Lib.SUChart.adj_sub]
    abel
  obtain ⟨c, hc, C, k, hC, K', h⟩ := (hf.neg).add (hf.adj.neg)
  refine ⟨c, hc, C, k, hC, K', fun R hR n s s' α β => ?_⟩
  show |(varG K X (M R) - varG K X (cutM K χ R (M R))) n s s' α β| ≤ _
  rw [e R hR]
  have := h R hR n s s' α β
  rw [sub_eq_add_neg]
  exact this

/-- **The lines `varN ℳ - varN(χ_Rℳ)` are far.** -/
theorem far_varN {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) :
    FarR (finePtSites K.b) (jointLinkSites K.b) fun R => varN K W0 X (M R) - varN K W0 X (cutM K χ R (M R)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set Kj := jointKker K W0 X
  have hK : SBnd (jointLinkSites K.b) (jointLinkSites K.b) Kj.adj := (sbnd_of_bnd (bnd_Kj K W0 X)).adj
  have hMc : KR (finePtSites K.b) (jointLinkSites K.b) fun R => cutM K χ R (M R) :=
    hM.cutoff (fun R => chiR χ R) fun R y => YMFlow.Lib.Misc.chiR_abs hχ R y
  have hf := (far_mul (sok_jointLink hb) (finCell_jointLink hb) hK (cutR_sub hχ hM).adj).adj
  have hs : ∀ (F : ℝ → TKer N (Pt ℤ) JLink), KR (finePtSites K.b) (jointLinkSites K.b) F → ∀ R, 2 ≤ R →
      (F R).MulSummable Kj := fun F hF R hR =>
    mulSummable_adj (mulSummable_sbnd_kr (sok_jointLink hb) (finCell_jointLink hb) hK hF.adj hR)
  obtain ⟨c, hc, C, k, hC, K', h⟩ := hf
  refine ⟨c, hc, C, k, hC, K', fun R hR n s s' α β => ?_⟩
  have e : varN K W0 X (M R) - varN K W0 X (cutM K χ R (M R)) =
      (Kj.adj.mul (M R - cutM K χ R (M R)).adj).adj := by
    rw [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions, YMFlow.Lib.SUChart.adj_adj_Compositions]
    exact (YMFlow.Lib.Resolvent.sub_mul_of _ _ _ (hs M hM R hR) (hs _ hMc R hR)).symm
  show |(varN K W0 X (M R) - varN K W0 X (cutM K χ R (M R))) n s s' α β| ≤ _
  rw [e]
  exact h R hR n s s' α β

end Joint

end YMFlow.M3.Proofs.Compare
