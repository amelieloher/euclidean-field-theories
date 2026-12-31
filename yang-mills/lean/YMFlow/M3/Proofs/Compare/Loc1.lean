module

public import YMFlow.Lib.Misc.PE1
public import YMFlow.M3.Proofs.Compare.Grow
public import YMFlow.M3.Proofs.Compare.Asm
public import YMFlow.M3.Proofs.Compare.Bnds

/-!
# l.compare: growth and far lines of products, adjoints, embeddings and cutoffs

`kr_mul`: an exponentially decaying kernel times a family of polynomial growth grows polynomially; adjoints, sums
and the embeddings `sG`, `sN` keep `KR` and `FarR`; `cutR_sub`: `ℳ - χ_Rℳ` vanishes at the displacements below `R`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

section Gen

variable {S S' S'' : Type} {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''}

theorem adj_entry {F : TKer N S S'} (n : Fin 3) (s' : S') (s : S) (α β : LieIdx N) : F.adj n s' s α β = F n s s' β α :=
  rfl

theorem SBnd.adj {F : TKer N S S'} (h : SBnd dS dS' F) : SBnd dS' dS F.adj := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  refine ⟨c, hc, C, hC, K, fun n s' s α β => ?_⟩
  rw [adj_entry]
  refine (h n s s' β α).trans (le_of_eq ?_)
  rw [YMFlow.Lib.Misc.enorm4_sub_comm, add_right_comm]

theorem FarR.adj {F : ℝ → TKer N S S'} (h : FarR dS dS' F) : FarR dS' dS fun R => (F R).adj := by
  obtain ⟨c, hc, C, k, hC, K, h⟩ := h
  refine ⟨c, hc, C, k, hC, K, fun R hR n s' s α β => ?_⟩
  show |F R n s s' β α| ≤ _
  refine (h R hR n s s' β α).trans (le_of_eq ?_)
  rw [YMFlow.Lib.Misc.enorm4_sub_comm, add_right_comm]

theorem KR.adj {F : ℝ → TKer N S S'} (h : KR dS dS' F) : KR dS' dS fun R => (F R).adj := by
  obtain ⟨C, k, hC, K, h⟩ := h
  refine ⟨C, k, hC, K, fun R hR n s' s α β => ?_⟩
  show |F R n s s' β α| ≤ _
  refine (h R hR n s s' β α).trans (le_of_eq ?_)
  rw [add_right_comm]

theorem KR.add {F G : ℝ → TKer N S S'} (hF : KR dS dS' F) (hG : KR dS dS' G) : KR dS dS' fun R => F R + G R := by
  obtain ⟨C, k, hC, K, hF⟩ := hF
  obtain ⟨C', k', hC', K', hG⟩ := hG
  refine ⟨C + C', max k k', by positivity, K + K', fun R hR n s s' α β => ?_⟩
  set Y := 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')
  have hY : 1 ≤ Y := by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s), YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos s')]
  have hR1 : 1 ≤ R := by linarith
  have h1 : R ^ k ≤ R ^ max k k' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have h2 : R ^ k' ≤ R ^ max k k' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_right _ _)
  have h3 : Y ^ K ≤ Y ^ (K + K') := pow_le_pow_right₀ hY (by omega)
  have h4 : Y ^ K' ≤ Y ^ (K + K') := pow_le_pow_right₀ hY (by omega)
  have hR0 : 0 ≤ R ^ max k k' := Real.rpow_nonneg (by linarith) _
  show |F R n s s' α β + G R n s s' α β| ≤ _
  refine (abs_add_le _ _).trans ?_
  have a1 := (hF R hR n s s' α β).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h3 (by positivity) (by positivity))
  have a2 := (hG R hR n s s' α β).trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hC') h4 (by positivity) (by positivity))
  nlinarith

theorem KR.smul {F : ℝ → TKer N S S'} (hF : KR dS dS' F) (c : ℝ → ℝ) (hc : ∀ R, 2 ≤ R → |c R| ≤ 1) :
    KR dS dS' fun R => c R • F R := by
  obtain ⟨C, k, hC, K, hF⟩ := hF
  refine ⟨C, k, hC, K, fun R hR n s s' α β => ?_⟩
  show |c R * F R n s s' α β| ≤ _
  rw [abs_mul]
  have := hF R hR n s s' α β
  have h0 : 0 ≤ |F R n s s' α β| := abs_nonneg _
  nlinarith [hc R hR, abs_nonneg (c R)]

theorem KR.neg {F : ℝ → TKer N S S'} (hF : KR dS dS' F) : KR dS dS' fun R => -F R := by
  have := hF.smul (fun _ => -1) fun _ _ => by norm_num
  simpa only [neg_one_smul] using this

theorem KR.sub {F G : ℝ → TKer N S S'} (hF : KR dS dS' F) (hG : KR dS dS' G) : KR dS dS' fun R => F R - G R := by
  have := hF.add hG.neg
  simpa only [sub_eq_add_neg] using this

/-- **Products with an exponentially decaying kernel keep the polynomial growth.** -/
theorem kr_mul (hF : SOk dS') (hE : FinCell dS') {F : TKer N S S'} (hD : SBnd dS dS' F) {G : ℝ → TKer N S' S''}
    (hG : KR dS' dS'' G) : KR dS dS'' fun R => F.mul (G R) := by
  obtain ⟨c, hc, CF, hCF, KF, hFb⟩ := hD
  obtain ⟨CG, k, hCG, KG, hGb⟩ := hG
  obtain ⟨A₁, hA₁, hA₁b⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, 0 ≤ d → (1 + d) ^ (KF + KG) * Real.exp (-(c * d)) ≤ A * Real.exp (-(c / 2 * d)) :=
    ⟨_, YMFlow.Lib.Series.powA_nonneg (KF + KG) hc, fun _ hd => YMFlow.Lib.Series.pow_exp_le (KF + KG) hc hd⟩
  obtain ⟨A₂, hA₂, hA₂b⟩ := sites_tsum_le hF hE (show 0 < c / 2 by positivity)
  set nL : ℝ := (Fintype.card (LieIdx N) : ℝ)
  refine ⟨9 * nL * (2 ^ KF * CF * CG * A₁) * A₂, k, by positivity, KF + KG, fun R hR n s s'' α β => ?_⟩
  set Y := 1 + enorm4 (dS.pos s) + enorm4 (dS''.pos s'')
  have hY : 1 ≤ Y := by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s), YMFlow.Lib.Misc.enorm4_nonneg (dS''.pos s'')]
  have hR0 : 0 < R := by linarith
  set g : S' → ℝ := fun s' => Real.exp (-(c / 2 * enorm4 (dS'.pos s' - dS.pos s)))
  have hg : Summable g := summable_sites hF hE (show 0 < c / 2 by positivity) (dS.pos s)
  have hgs : ∑' s', g s' ≤ A₂ := hA₂b (dS.pos s)
  have hRk : 0 ≤ R ^ k := Real.rpow_nonneg hR0.le k
  have hE0 : 0 ≤ 2 ^ KF * CF * CG * A₁ * R ^ k * Y ^ (KF + KG) := by positivity
  have key : ∀ (a b : Fin 3) (s' : S') (γ : LieIdx N), |F a s s' α γ| * |G R b s' s'' γ β| ≤
      (2 ^ KF * CF * CG * A₁ * R ^ k * Y ^ (KF + KG)) * g s' := fun a b s' γ => by
    have h1 := hFb a s s' α γ
    have h2 := hGb R hR b s' s'' γ β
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
    have hp2 : (1 + enorm4 (dS'.pos s') + enorm4 (dS''.pos s'')) ^ KG ≤ Y ^ KG * (1 + d) ^ KG := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
    have hA := hA₁b d hd0
    have hex : Real.exp (-(c / 2 * d)) = g s' := by simp only [g, t2]
    calc |F a s s' α γ| * |G R b s' s'' γ β|
        ≤ (CF * (2 ^ KF * Y ^ KF * (1 + d) ^ KF) * Real.exp (-(c * d))) * (CG * R ^ k * (Y ^ KG * (1 + d) ^ KG)) := by
          refine mul_le_mul (h1.trans ?_) (h2.trans ?_) (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hCF) (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_left hp2 (mul_nonneg hCG hRk)
      _ = 2 ^ KF * CF * CG * R ^ k * Y ^ (KF + KG) * ((1 + d) ^ (KF + KG) * Real.exp (-(c * d))) := by
          rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ KF * CF * CG * R ^ k * Y ^ (KF + KG) * (A₁ * Real.exp (-(c / 2 * d))) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by rw [hex]; ring
  have := mul_entry_le (fun s' => (Real.exp_pos _).le) hg hgs n s s'' α β hE0 key
  calc |F.mul (G R) n s s'' α β| ≤ 9 * nL * (2 ^ KF * CF * CG * A₁ * R ^ k * Y ^ (KF + KG)) * A₂ := this
    _ = _ := by ring

/-- The cutoff by a function with values in `[-1, 1]` keeps the growth. -/
theorem KR.cutoff {F : ℝ → TKer N S S'} (hF : KR dS dS' F) (ψ : ℝ → (Dir → ℝ) → ℝ) (hψ : ∀ R y, |ψ R y| ≤ 1) :
    KR dS dS' fun R => (F R).cutoff dS dS' (ψ R) := by
  obtain ⟨C, k, hC, K, hF⟩ := hF
  refine ⟨C, k, hC, K, fun R hR n s s' α β => ?_⟩
  show |ψ R (dS.pos s - dS'.pos s') * F R n s s' α β| ≤ _
  rw [abs_mul]
  have := hF R hR n s s' α β
  have h0 : 0 ≤ |F R n s s' α β| := abs_nonneg _
  nlinarith [hψ R (dS.pos s - dS'.pos s'), abs_nonneg (ψ R (dS.pos s - dS'.pos s'))]

theorem chiR_eq_one {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {y : Dir → ℝ} (hy : enorm4 y < R) :
    chiR χ R y = 1 := by
  have hy0 := YMFlow.Lib.Misc.enorm4_nonneg y
  have h1 : esq y / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), YMFlow.Lib.Misc.esq_eq_sq]
    nlinarith
  exact hχ.2.2.1 _ (div_nonneg (by rw [YMFlow.Lib.Misc.esq_eq_sq]; positivity) (sq_nonneg _)) h1

/-- **`ℳ - χ_Rℳ` vanishes below `R`.** -/
theorem cutR_sub {χ : ℝ → ℝ} (hχ : IsCutoff χ) {M : ℝ → TKer N S S'} (hM : KR dS dS' M) :
    CutR dS dS' fun R => M R - (M R).cutoff dS dS' (chiR χ R) := by
  obtain ⟨C, k, hC, K, hM⟩ := hM
  refine ⟨2 * C, k, by positivity, K, fun R hR n s s' α β => ⟨?_, fun h => ?_⟩⟩
  · have e : M R n s s' α β - chiR χ R (dS.pos s - dS'.pos s') * M R n s s' α β =
        (1 - chiR χ R (dS.pos s - dS'.pos s')) * M R n s s' α β := by ring
    show |M R n s s' α β - chiR χ R (dS.pos s - dS'.pos s') * M R n s s' α β| ≤ _
    rw [e, abs_mul]
    have h1 : |1 - chiR χ R (dS.pos s - dS'.pos s')| ≤ 2 := by
      have := YMFlow.Lib.Misc.chiR_abs hχ R (dS.pos s - dS'.pos s')
      rw [abs_le] at this ⊢; constructor <;> linarith
    have := hM R hR n s s' α β
    have h0 : 0 ≤ |M R n s s' α β| := abs_nonneg _
    have h2 : 0 ≤ C * R ^ k * (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ K := h0.trans this
    nlinarith
  · show M R n s s' α β - chiR χ R (dS.pos s - dS'.pos s') * M R n s s' α β = 0
    rw [chiR_eq_one hχ (by linarith) h]
    ring

end Gen

section Emb

variable {b : ℕ}

theorem kr_rhs_nonneg {C k R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R ^ k) (K : ℕ) (p q : Dir → ℝ) :
    0 ≤ C * R ^ k * (1 + enorm4 p + enorm4 q) ^ K :=
  mul_nonneg (mul_nonneg hC hR) (pow_nonneg (by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg p, YMFlow.Lib.Misc.enorm4_nonneg q]) _)

theorem far_rhs_nonneg {C k R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R ^ k) (K : ℕ) (p q : Dir → ℝ) (z : ℝ) :
    0 ≤ C * R ^ k * (1 + enorm4 p + enorm4 q) ^ K * Real.exp z :=
  mul_nonneg (kr_rhs_nonneg hC hR K p q) (Real.exp_pos _).le

theorem far_sG {F : ℝ → TKer N JLink JLink} (h : FarR (jointLinkSites b) (jointLinkSites b) F) :
    FarR (jointSiteSites b) (jointSiteSites b) fun R => sG (F R) := by
  obtain ⟨c, hc, C, k, hC, K, h⟩ := h
  refine ⟨c, hc, C, k, hC, K, fun R hR n s s' α β => ?_⟩
  have hR0 : 0 ≤ R ^ k := Real.rpow_nonneg (by linarith) k
  rcases s with e | x <;> rcases s' with e' | x'
  · exact h R hR n e e' α β
  all_goals
    show |(0 : LieEnd N) α β| ≤ _
    rw [Matrix.zero_apply, abs_zero]
    exact far_rhs_nonneg hC hR0 _ _ _ _

theorem far_sN {F : ℝ → TKer N (Pt ℤ) JLink} (h : FarR (finePtSites b) (jointLinkSites b) F) :
    FarR (jointSiteSites b) (jointSiteSites b) fun R => sN (F R) := by
  obtain ⟨c, hc, C, k, hC, K, h⟩ := h
  refine ⟨c, hc, C, k, hC, K, fun R hR n s s' α β => ?_⟩
  have hR0 : 0 ≤ R ^ k := Real.rpow_nonneg (by linarith) k
  rcases s with e | x <;> rcases s' with e' | x'
  · show |(0 : LieEnd N) α β| ≤ _
    rw [Matrix.zero_apply, abs_zero]; exact far_rhs_nonneg hC hR0 _ _ _ _
  · show |(0 : LieEnd N) α β| ≤ _
    rw [Matrix.zero_apply, abs_zero]; exact far_rhs_nonneg hC hR0 _ _ _ _
  · exact h R hR n x e' α β
  · show |(0 : LieEnd N) α β| ≤ _
    rw [Matrix.zero_apply, abs_zero]; exact far_rhs_nonneg hC hR0 _ _ _ _

theorem kr_sG {F : ℝ → TKer N JLink JLink} (h : KR (jointLinkSites b) (jointLinkSites b) F) :
    KR (jointSiteSites b) (jointSiteSites b) fun R => sG (F R) := by
  obtain ⟨C, k, hC, K, h⟩ := h
  refine ⟨C, k, hC, K, fun R hR n s s' α β => ?_⟩
  have hR0 : 0 ≤ R ^ k := Real.rpow_nonneg (by linarith) k
  rcases s with e | x <;> rcases s' with e' | x'
  · exact h R hR n e e' α β
  all_goals
    show |(0 : LieEnd N) α β| ≤ _
    rw [Matrix.zero_apply, abs_zero]
    exact kr_rhs_nonneg hC hR0 _ _ _

theorem kr_sN {F : ℝ → TKer N (Pt ℤ) JLink} (h : KR (finePtSites b) (jointLinkSites b) F) :
    KR (jointSiteSites b) (jointSiteSites b) fun R => sN (F R) := by
  obtain ⟨C, k, hC, K, h⟩ := h
  refine ⟨C, k, hC, K, fun R hR n s s' α β => ?_⟩
  have hR0 : 0 ≤ R ^ k := Real.rpow_nonneg (by linarith) k
  rcases s with e | x <;> rcases s' with e' | x'
  · show |(0 : LieEnd N) α β| ≤ _
    rw [Matrix.zero_apply, abs_zero]; exact kr_rhs_nonneg hC hR0 _ _ _
  · show |(0 : LieEnd N) α β| ≤ _
    rw [Matrix.zero_apply, abs_zero]; exact kr_rhs_nonneg hC hR0 _ _ _
  · exact h R hR n x e' α β
  · show |(0 : LieEnd N) α β| ≤ _
    rw [Matrix.zero_apply, abs_zero]; exact kr_rhs_nonneg hC hR0 _ _ _

end Emb

end YMFlow.M3.Proofs.Compare
