module

public import YMFlow.M3.Proofs.Annulus.NchiLoop
public import YMFlow.M3.Proofs.Annulus.GrowthG

/-!
# l.annulus, helper: the size of the loops with `𝒩^χ` (B:976-986)

With `W = 3 + |z|`: the loops of the ghost graphs with `𝒩^χ` at one slot are at most `Q R² W^M n` where `n` bounds the
frame of `𝒩^χ` (`slot1_bd`, `slot2_bd`; the frames of `𝒢_R`, `𝒩_R` grow polynomially, `growth_G`, `growth_N`), and
the numerics of the near (`|z| < R/4`) and far (`|z| > 4R`) tails (`near_num`, `far_num`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT n3)

variable {N : ℕ}

lemma endp_off4 (e : Link ℤ) (b : Bool) : enorm4 (ptR (endp e b) - midpt e) = 1 / 2 := by
  cases b
  · have h1 : ptR (endp e false) - midpt e = (-(1 / 2) : ℝ) • (Pi.single e.2 1 : Dir → ℝ) := by
      funext k; simp [endp, midpt, ptR]
    rw [h1, enorm4_half]; norm_num
  · have h2 : ptR (endp e true) - midpt e = (1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ) := by
      funext k; simp [endp, midpt, ptR, Link.tgt, YMFlow.unit, Pi.single_apply]; split_ifs <;> ring
    rw [h2, enorm4_half]; norm_num

lemma enorm4_endp_le (e : Link ℤ) (b : Bool) : enorm4 (ptR (endp e b)) ≤ enorm4 (midpt e) + 1 / 2 := by
  have := YMFlow.Lib.Taylor.enorm4_add_le (ptR (endp e b) - midpt e) (midpt e)
  rw [sub_add_cancel, endp_off4] at this; linarith

/-- The positions in a loop at separation `z`. -/
lemma pos_bds (a d : Dir) (v : Pt ℤ) :
    enorm4 (midpt (v, d)) ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) + 1 / 2 := by
  have := enorm4_sub_le (midpt ((0 : Pt ℤ), a)) (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  rw [sub_sub_cancel, enorm4_midpt0] at this; linarith

lemma one_add_log_le {R : ℝ} (hR : 0 < R) : 1 + Real.log R ≤ R := by
  have := Real.log_le_sub_one_of_pos hR; linarith

/-- **The loop by `W = 3 + |z|`.** -/
lemma loop_W (X : Lie N) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ)) (a d : Dir) (b' b : Bool)
    (v : Pt ℤ) {g n₂ n₁ : ℝ} (hg0 : 0 ≤ g) (hn₂ : 0 ≤ n₂) (hn₁ : 0 ≤ n₁)
    (hg : ∀ γ β, n3 (tT fun t => G.frame X linkSites linkSites t ((0 : Pt ℤ), a) (v, d) γ β) ≤ g)
    (h₂ : ∀ γ β, n3 (tT fun t => N₂.frame X ptSites linkSites t (endp ((0 : Pt ℤ), a) b') (v, d) γ β) ≤ n₂)
    (h₁ : ∀ γ β, n3 (tT fun t => N₁.frame X ptSites linkSites t (endp (v, d) b) ((0 : Pt ℤ), a) γ β) ≤ n₁) :
    |tT (gLoop X N₁ N₂ G a d b' b v) 2| ≤
      Kl X * (3 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ 4 * (g * n₂ * n₁) := by
  set i₀ : Link ℤ := ((0 : Pt ℤ), a)
  set j₀ : Link ℤ := (v, d)
  set z := midpt i₀ - midpt j₀
  have hw := YMFlow.Lib.Misc.enorm4_nonneg z
  have hzn : ‖z‖ ≤ enorm4 z := Lib.Poly.norm_le_enorm4 z
  have hr₂ : |tri (midpt i₀) (ptR (endp i₀ b')) (midpt j₀)| ≤ enorm4 z := by
    refine (abs_tri_le _ _ _).trans ?_
    have : midpt j₀ - midpt i₀ = -z := by simp only [z]; abel
    rw [this, norm_neg]
    calc ‖ptR (endp i₀ b') - midpt i₀‖ * ‖z‖ ≤ 1 * enorm4 z :=
          mul_le_mul (endp_off i₀ b') hzn (norm_nonneg _) zero_le_one
      _ = enorm4 z := one_mul _
  have hr₁ : |tri (midpt j₀) (ptR (endp j₀ b)) (midpt i₀)| ≤ enorm4 z := by
    refine (abs_tri_le _ _ _).trans ?_
    calc ‖ptR (endp j₀ b) - midpt j₀‖ * ‖z‖ ≤ 1 * enorm4 z :=
          mul_le_mul (endp_off j₀ b) hzn (norm_nonneg _) zero_le_one
      _ = enorm4 z := one_mul _
  have cfr : ∀ {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (s : S) (s' : S'),
      Lib.Taylor.SmoothM fun t => K.frame X dS dS' t s s' := fun dS dS' K s s' α β =>
    YMFlow.Lib.Ward.contDiff_frame X dS dS' K s s' α β
  have h := loop_size X (cfr _ _ G i₀ j₀) (cfr _ _ N₂ (endp i₀ b') j₀) (cfr _ _ N₁ (endp j₀ b) i₀) hw hr₂ hr₁
    hg0 hn₂ hg h₂ h₁
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Kl_nonneg X)) (by positivity))
  rw [show (3 + enorm4 z) ^ 4 = ((3 + enorm4 z) ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2

/-- **The loop with `𝒩^χ` (any kernel `K`) at the first slot.** -/
theorem slot1_bd {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} (hX : ‖X‖ ≤ 1)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) :
    ∃ Q, 0 ≤ Q ∧ ∃ M0 : ℕ, ∀ R, 2 ≤ R → ∀ (K : TKer N (Pt ℤ) (Link ℤ)) (a d : Dir) (b' b : Bool) (v : Pt ℤ)
      (n : ℝ), 0 ≤ n →
      (∀ γ β, n3 (tT fun t => K.frame X ptSites linkSites t (endp (v, d) b) ((0 : Pt ℤ), a) γ β) ≤ n) →
      |tT (gLoop X K (M3.nOf X (S R)) (G R) a d b' b v) 2| ≤
        Q * R ^ 2 * (3 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ M0 * n := by
  obtain ⟨KG, hKG, mG, hG⟩ := growth_G hF
  obtain ⟨KN, hKN, mN, hN⟩ := growth_N hX hF
  refine ⟨Kl X * KG * KN, by have := Kl_nonneg X; positivity, mG + mN + 4,
    fun R hR K a d b' b v n hn hK => ?_⟩
  have hR0 : 0 < R := by linarith
  set w := enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  have hj := pos_bds a d v
  have hi := enorm4_midpt0 a
  have he := enorm4_endp_le ((0 : Pt ℤ), a) b'
  have hl := one_add_log_le hR0
  have hl0 : 0 ≤ 1 + Real.log R := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R); linarith
  have hW1 : 1 ≤ 3 + w := by linarith
  have hg : ∀ γ β, n3 (tT fun t => (G R).frame X linkSites linkSites t ((0 : Pt ℤ), a) (v, d) γ β) ≤
      KG * R * (3 + w) ^ mG := fun γ β => by
    refine (hG R hR _ _ γ β).trans ?_
    have : (1 + enorm4 (midpt ((0 : Pt ℤ), a)) + enorm4 (midpt (v, d))) ^ mG ≤ (3 + w) ^ mG :=
      pow_le_pow_left₀ (by have := YMFlow.Lib.Misc.enorm4_nonneg (midpt (v, d)); positivity) (by linarith) mG
    gcongr
    exact pow_nonneg (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt (v, d)),
      YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a)), YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp ((0 : Pt ℤ), a) b')),
      YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp (v, d) b))]) _
  have h₂ : ∀ γ β, n3 (tT fun t => (M3.nOf X (S R)).frame X ptSites linkSites t (endp ((0 : Pt ℤ), a) b')
      (v, d) γ β) ≤ KN * R * (3 + w) ^ mN := fun γ β => by
    refine (hN R hR _ _ γ β).trans ?_
    have : (1 + enorm4 (ptR (endp ((0 : Pt ℤ), a) b')) + enorm4 (midpt (v, d))) ^ mN ≤ (3 + w) ^ mN :=
      pow_le_pow_left₀ (by
        have := YMFlow.Lib.Misc.enorm4_nonneg (midpt (v, d))
        have := YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp ((0 : Pt ℤ), a) b')); positivity) (by linarith) mN
    gcongr
    exact pow_nonneg (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt (v, d)),
      YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a)), YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp ((0 : Pt ℤ), a) b')),
      YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp (v, d) b))]) _
  refine (loop_W X K _ _ a d b' b v (by positivity) (by positivity) hn hg h₂ hK).trans (le_of_eq ?_)
  simp only [pow_add]; ring

/-- **The loop with `𝒩^χ` (any kernel `K`) at the second slot.** -/
theorem slot2_bd {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} (hX : ‖X‖ ≤ 1)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) :
    ∃ Q, 0 ≤ Q ∧ ∃ M0 : ℕ, ∀ R, 2 ≤ R → ∀ (K : TKer N (Pt ℤ) (Link ℤ)) (a d : Dir) (b' b : Bool) (v : Pt ℤ)
      (n : ℝ), 0 ≤ n →
      (∀ γ β, n3 (tT fun t => K.frame X ptSites linkSites t (endp ((0 : Pt ℤ), a) b') (v, d) γ β) ≤ n) →
      |tT (gLoop X (M3.nOf X (S R)) K (G R) a d b' b v) 2| ≤
        Q * R ^ 2 * (3 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ M0 * n := by
  obtain ⟨KG, hKG, mG, hG⟩ := growth_G hF
  obtain ⟨KN, hKN, mN, hN⟩ := growth_N hX hF
  refine ⟨Kl X * KG * KN, by have := Kl_nonneg X; positivity, mG + mN + 4,
    fun R hR K a d b' b v n hn hK => ?_⟩
  have hR0 : 0 < R := by linarith
  set w := enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  have hj := pos_bds a d v
  have hi := enorm4_midpt0 a
  have he := enorm4_endp_le (v, d) b
  have hl := one_add_log_le hR0
  have hl0 : 0 ≤ 1 + Real.log R := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R); linarith
  have hW1 : 1 ≤ 3 + w := by linarith
  have hg : ∀ γ β, n3 (tT fun t => (G R).frame X linkSites linkSites t ((0 : Pt ℤ), a) (v, d) γ β) ≤
      KG * R * (3 + w) ^ mG := fun γ β => by
    refine (hG R hR _ _ γ β).trans ?_
    have : (1 + enorm4 (midpt ((0 : Pt ℤ), a)) + enorm4 (midpt (v, d))) ^ mG ≤ (3 + w) ^ mG :=
      pow_le_pow_left₀ (by have := YMFlow.Lib.Misc.enorm4_nonneg (midpt (v, d)); positivity) (by linarith) mG
    gcongr
    exact pow_nonneg (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt (v, d)),
      YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a)), YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp ((0 : Pt ℤ), a) b')),
      YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp (v, d) b))]) _
  have h₁ : ∀ γ β, n3 (tT fun t => (M3.nOf X (S R)).frame X ptSites linkSites t (endp (v, d) b)
      ((0 : Pt ℤ), a) γ β) ≤ KN * R * (3 + w) ^ mN := fun γ β => by
    refine (hN R hR _ _ γ β).trans ?_
    have : (1 + enorm4 (ptR (endp (v, d) b)) + enorm4 (midpt ((0 : Pt ℤ), a))) ^ mN ≤ (3 + w) ^ mN :=
      pow_le_pow_left₀ (by
        have := YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp (v, d) b)); positivity) (by linarith) mN
    gcongr
    exact pow_nonneg (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt (v, d)),
      YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a)), YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp ((0 : Pt ℤ), a) b')),
      YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp (v, d) b))]) _
  refine (loop_W X _ K _ a d b' b v (by positivity) hn (by positivity) hg hK h₁).trans (le_of_eq ?_)
  simp only [pow_add]; ring

/-- The near tail: `Q R² W^M n ≤ Q C R⁻⁵` for `W ≤ R`, `n ≤ C R^{-(M+7)}`. -/
lemma near_num {Q C R W n : ℝ} {M : ℕ} (hQ : 0 ≤ Q) (hR : 1 ≤ R) (hW0 : 0 ≤ W) (hW : W ≤ R)
    (hn : n ≤ C * (R ^ (M + 7))⁻¹) (hn0 : 0 ≤ n) : Q * R ^ 2 * W ^ M * n ≤ Q * C * (R ^ 5)⁻¹ := by
  have hR0 : 0 < R := by linarith
  calc Q * R ^ 2 * W ^ M * n ≤ Q * R ^ 2 * R ^ M * (C * (R ^ (M + 7))⁻¹) := by
        gcongr
    _ = Q * C * (R ^ 5)⁻¹ := by
        rw [pow_add]; field_simp

/-- The far tail: `Q R² W^M n ≤ Q C 3^M 2^{M+11} R⁻¹ u⁻⁸` for `R ≤ u`, `W ≤ 3u`, `u ≤ 2s`, `n ≤ C s^{-(M+11)}`. -/
lemma far_num {Q C R W n u s : ℝ} {M : ℕ} (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hR : 0 < R) (hRu : R ≤ u) (hW0 : 0 ≤ W)
    (hW : W ≤ 3 * u) (hus : u ≤ 2 * s) (hn : n ≤ C * (s ^ (M + 11))⁻¹) (hn0 : 0 ≤ n) :
    Q * R ^ 2 * W ^ M * n ≤ Q * C * 3 ^ M * 2 ^ (M + 11) * R⁻¹ * (u ^ 8)⁻¹ := by
  have hu : 0 < u := hR.trans_le hRu
  have hs : 0 < s := by linarith
  have h1 : (s ^ (M + 11))⁻¹ ≤ 2 ^ (M + 11) * (u ^ (M + 11))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ hu.le (by linarith) _
  have h3 : R ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hR.le hRu 3
  calc Q * R ^ 2 * W ^ M * n ≤ Q * R ^ 2 * (3 * u) ^ M * (C * (2 ^ (M + 11) * (u ^ (M + 11))⁻¹)) := by
        gcongr
        exact hn.trans (mul_le_mul_of_nonneg_left h1 hC)
    _ = Q * C * 3 ^ M * 2 ^ (M + 11) * R⁻¹ * (u ^ 8)⁻¹ * (R ^ 3 / u ^ 3) := by
        rw [mul_pow, pow_add]; field_simp; ring
    _ ≤ Q * C * 3 ^ M * 2 ^ (M + 11) * R⁻¹ * (u ^ 8)⁻¹ * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; exact h3
    _ = _ := mul_one _

end YMFlow.M3.Proofs.Annulus
