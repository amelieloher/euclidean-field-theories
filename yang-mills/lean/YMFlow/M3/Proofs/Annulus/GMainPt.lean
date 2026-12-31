module

public import YMFlow.M3.Proofs.Annulus.GPoint

/-!
# l.annulus, helper: the main ghost loop at one configuration (B:976-982)

For the families `𝒢_R`, `𝒩_R = 𝒮_R𝒟*` of l.kernels, `[t²]` of the loop of one configuration with separation
`z = m_i - m_j`, `R/4 ≤ |z| ≤ 4R`, is `[t²]` of the continuum loop `gCont` up to `C R⁻⁵` (`gmain_pt`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

/-- A uniform constant over a finite type. -/
lemma unif {ι : Type} [Fintype ι] {P : ι → ℝ → Prop} (hP : ∀ i, ∃ C, 0 ≤ C ∧ P i C)
    (hmono : ∀ i C C', C ≤ C' → P i C → P i C') : ∃ C, 0 ≤ C ∧ ∀ i, P i C := by
  choose C hC0 hC using hP
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun i => hmono i _ _ ?_ (hC i)⟩
  exact Finset.single_le_sum (fun b _ => hC0 b) (Finset.mem_univ i)

lemma cline_of {m : ℕ} {L : ℝ → ℝ → (Dir → ℝ) → LieEnd N}
    (hs : ∀ t R w, 0 < R → w ≠ 0 → L t R (R • w) = (R ^ m)⁻¹ • L (R ^ 2 * t) 1 w)
    (hsm : ∀ R : ℝ, R ≠ 0 → ∀ p : P3, p.2.2 ≠ 0 → SmE (fun q : P3 => L q.1 R q.2.2) p) : CLine m L := by
  refine ⟨fun R hR y hy α β => contDiff_iff_contDiffAt.2 fun t => ?_,
    fun j α β => BdR.lineM hs (hsm 1 one_ne_zero) (by norm_num) j α β⟩
  have h := (hsm R (by linarith) (t, 0, y) hy α β).comp t (f := fun t : ℝ => ((t, 0, y) : P3)) (by fun_prop)
  exact h.of_le (WithTop.coe_le_coe.2 le_top)

lemma cline_Gcirc (X : Lie N) (a d : Dir) : CLine 2 (fun t R y => Gcirc X t R a d y) :=
  cline_of (fun t _ w hR _ => Gcirc_scale X t hR a d w) fun _ hR _ hp => sm_Gcirc X hR a d hp

lemma cline_Ncirc (X : Lie N) (a : Dir) : CLine 3 (fun t R y => Ncirc X t R a y) :=
  cline_of (fun t _ _ hR hw => Ncirc_scale X t hR a hw) fun _ hR _ hp => sm_Ncirc X hR a hp

lemma endp_off (e : Link ℤ) (b : Bool) : ‖ptR (endp e b) - midpt e‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs]
  cases b <;> by_cases h : i = e.2 <;>
    simp [endp, ptR, midpt, Link.tgt, unit, h] <;> norm_num [abs_of_pos]

/-- The continuum loop of the main ghost graph at the separation `z`. -/
def gCont (X : Lie N) (R : ℝ) (a d : Dir) (z : Dir → ℝ) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ γ, ∑ ε, Gcirc X t R a d z γ ε *
    Matrix.trace (Cm N γ * Ncirc X t R d z * Cm N ε * Ncirc X t R a (-z))

/-- **The main ghost loop at one configuration.** -/
theorem gmain_pt {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (X : Lie N) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      R / 4 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 4 * R →
      |tT (gLoop X (M3.nOf X (S R)) (M3.nOf X (S R)) (G R) a d b' b v) 2 -
        taylorCoeff 2 (gCont X R a d (midpt ((0 : Pt ℤ), a) - midpt (v, d)))| ≤ C * (R ^ 5)⁻¹ := by
  choose FG FS FN hFG using hF.2.1
  -- the constants of the lines
  obtain ⟨cG, hcG0, hcG⟩ := unif (ι := Dir × Dir) (P := fun ad C => ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R,
      MR R (tM fun t => Gcirc X t R ad.1 ad.2 y) ≤ C * (R ^ 2)⁻¹) (fun ad => mr_line (cline_Gcirc X ad.1 ad.2))
    (fun _ C C' h hP R hR y hy => (hP R hR y hy).trans (mul_le_mul_of_nonneg_right h (by positivity)))
  obtain ⟨cN, hcN0, hcN⟩ := unif (ι := Dir) (P := fun a C => ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R,
      MR R (tM fun t => Ncirc X t R a y) ≤ C * (R ^ 3)⁻¹) (fun a => mr_line (cline_Ncirc X a))
    (fun _ C C' h hP R hR y hy => (hP R hR y hy).trans (mul_le_mul_of_nonneg_right h (by positivity)))
  have e4 : (-4 : ℤ) = -(((2 : ℕ) : ℤ) + 2) := by norm_num
  have e5 : (-5 : ℤ) = -(((3 : ℕ) : ℤ) + 2) := by norm_num
  obtain ⟨dG, hdG0, hdG⟩ := unif (ι := Dir × Dir) (P := fun ad C => ∀ R, 32 ≤ R → ∀ y y' : Dir → ℝ,
      R / 4 ≤ enorm4 y → enorm4 y ≤ 4 * R → ‖y' - y‖ ≤ 1 → ∀ F : ℝ → LieEnd N, Lib.Taylor.SmoothM F →
      (∀ (j : Fin 3) α β, taylorCoeff j (fun t => (F t - Gcirc X t R ad.1 ad.2 y') α β) = FG j ad.1 ad.2 α β y') →
      MR R (tM F - tM fun t => Gcirc X t R ad.1 ad.2 y) ≤ C * (R ^ 2)⁻¹ * R⁻¹)
    (fun ad => mr_close (cline_Gcirc X ad.1 ad.2) (Fn := fun j α β => FG j ad.1 ad.2 α β)
      (fun j α β => e4 ▸ (hFG j).1 ad.1 ad.2 α β))
    (fun _ C C' h hP R hR y y' h1 h2 h3 F hc hag => (hP R hR y y' h1 h2 h3 F hc hag).trans
      (by have : 0 < R := by linarith
          gcongr))
  obtain ⟨dN, hdN0, hdN⟩ := unif (ι := Dir) (P := fun a C => ∀ R, 32 ≤ R → ∀ y y' : Dir → ℝ,
      R / 4 ≤ enorm4 y → enorm4 y ≤ 4 * R → ‖y' - y‖ ≤ 1 → ∀ F : ℝ → LieEnd N, Lib.Taylor.SmoothM F →
      (∀ (j : Fin 3) α β, taylorCoeff j (fun t => (F t - Ncirc X t R a y') α β) = FN j a α β y') →
      MR R (tM F - tM fun t => Ncirc X t R a y) ≤ C * (R ^ 3)⁻¹ * R⁻¹)
    (fun a => mr_close (cline_Ncirc X a) (Fn := fun j α β => FN j a α β) (fun j α β => e5 ▸ (hFG j).2.2.1 a α β))
    (fun _ C C' h hP R hR y y' h1 h2 h3 F hc hag => (hP R hR y y' h1 h2 h3 F hc hag).trans
      (by have : 0 < R := by linarith
          gcongr))
  set c := cG + cN + dG + dN
  refine ⟨(Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (7 * ((2 * KX X * (4 + 4 ^ 2) + 1) * c) ^ 3),
    by have := KC_nonneg N; have := KX_nonneg X; positivity, fun R hR a d b' b v hz1 hz2 => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR2 : (2 : ℝ) ≤ R := by linarith
  set i₀ : Link ℤ := ((0 : Pt ℤ), a)
  set j₀ : Link ℤ := (v, d)
  set z := midpt i₀ - midpt j₀
  have hzO : z ∈ OA (1 / 8) 8 R := ⟨by linarith, by linarith⟩
  have hnz1 : R / 4 ≤ enorm4 (-z) := by rw [YMFlow.Lib.Taylor.enorm4_neg]; exact hz1
  have hnz2 : enorm4 (-z) ≤ 4 * R := by rw [YMFlow.Lib.Taylor.enorm4_neg]; exact hz2
  have hnzO : -z ∈ OA (1 / 8) 8 R := ⟨by linarith, by linarith⟩
  have hz0 : z ≠ 0 := ne_zero_of_enorm4 ((by positivity : (0 : ℝ) < 1 / 8 * R).trans hzO.1)
  have hnz0 : -z ≠ 0 := neg_ne_zero.2 hz0
  -- the offsets
  set y₂ := ptR (endp i₀ b') - midpt j₀
  set y₁ := ptR (endp j₀ b) - midpt i₀
  have o₂ : ‖y₂ - z‖ ≤ 1 := by
    have : y₂ - z = ptR (endp i₀ b') - midpt i₀ := by simp only [y₂, z]; abel
    rw [this]; exact endp_off i₀ b'
  have o₁ : ‖y₁ - -z‖ ≤ 1 := by
    have : y₁ - -z = ptR (endp j₀ b) - midpt j₀ := by simp only [y₁, z]; abel
    rw [this]; exact endp_off j₀ b
  have hy₂ : 1 ≤ enorm4 y₂ := by
    have := (seg_OA hR hz1 hz2 o₂ (right_mem_segment ℝ z y₂)).1; linarith
  have hy₁ : 1 ≤ enorm4 y₁ := by
    have := (seg_OA hR hnz1 hnz2 o₁ (right_mem_segment ℝ (-z) y₁)).1; linarith
  have hz1' : 1 ≤ enorm4 z := by linarith
  -- the phases
  have hzn : ‖z‖ ≤ 4 * R := (Lib.Poly.norm_le_enorm4 z).trans hz2
  have hr₂ : |tri (midpt i₀) (ptR (endp i₀ b')) (midpt j₀)| ≤ 4 * R := by
    refine (abs_tri_le _ _ _).trans ?_
    have : midpt j₀ - midpt i₀ = -z := by simp only [z]; abel
    rw [this, norm_neg]
    calc ‖ptR (endp i₀ b') - midpt i₀‖ * ‖z‖ ≤ 1 * (4 * R) :=
          mul_le_mul (endp_off i₀ b') hzn (norm_nonneg _) zero_le_one
      _ = 4 * R := one_mul _
  have hr₁ : |tri (midpt j₀) (ptR (endp j₀ b)) (midpt i₀)| ≤ 4 * R := by
    refine (abs_tri_le _ _ _).trans ?_
    calc ‖ptR (endp j₀ b) - midpt j₀‖ * ‖z‖ ≤ 1 * (4 * R) :=
          mul_le_mul (endp_off j₀ b) hzn (norm_nonneg _) zero_le_one
      _ = 4 * R := one_mul _
  -- the lines
  have cfr : ∀ {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (s : S) (s' : S'),
      Lib.Taylor.SmoothM fun t => K.frame X dS dS' t s s' := fun dS dS' K s s' α β =>
    YMFlow.Lib.Ward.contDiff_frame X dS dS' K s s' α β
  have mono : ∀ {C C' s : ℝ}, C ≤ C' → 0 ≤ s → C * s ≤ C' * s := fun h hs => mul_le_mul_of_nonneg_right h hs
  have p2 : 0 ≤ (R ^ 2)⁻¹ := by positivity
  have p3 : 0 ≤ (R ^ 3)⁻¹ := by positivity
  have pu : 0 ≤ R⁻¹ := by positivity
  have b3 : MR R (tM fun t => Gcirc X t R a d z) ≤ c * (R ^ 2)⁻¹ :=
    (hcG (a, d) R hR z hzO).trans (mono (by linarith) p2)
  have b2 : MR R (tM fun t => Ncirc X t R d z) ≤ c * (R ^ 3)⁻¹ :=
    (hcN d R hR z hzO).trans (mono (by linarith) p3)
  have b1 : MR R (tM fun t => Ncirc X t R a (-z)) ≤ c * (R ^ 3)⁻¹ :=
    (hcN a R hR (-z) hnzO).trans (mono (by linarith) p3)
  have e3 : MR R (tM (fun t => (G R).frame X linkSites linkSites t i₀ j₀) - tM fun t => Gcirc X t R a d z) ≤
      c * (R ^ 2)⁻¹ * R⁻¹ := by
    refine (hdG (a, d) R hR z z hz1 hz2 (by simp) _ (cfr _ _ _ _ _) fun j α β => ?_).trans
      (mono (mono (by linarith) p2) pu)
    exact (hFG j).2.2.2 R hR2 |>.1 i₀ j₀ α β hz1'
  have e2 : MR R (tM (fun t => (M3.nOf X (S R)).frame X ptSites linkSites t (endp i₀ b') j₀) -
      tM fun t => Ncirc X t R d z) ≤ c * (R ^ 3)⁻¹ * R⁻¹ := by
    refine (hdN d R hR z y₂ hz1 hz2 o₂ _ (cfr _ _ _ _ _) fun j α β => ?_).trans
      (mono (mono (by linarith) p3) pu)
    exact (hFG j).2.2.2 R hR2 |>.2.2 (endp i₀ b') j₀ α β hy₂
  have e1 : MR R (tM (fun t => (M3.nOf X (S R)).frame X ptSites linkSites t (endp j₀ b) i₀) -
      tM fun t => Ncirc X t R a (-z)) ≤ c * (R ^ 3)⁻¹ * R⁻¹ := by
    refine (hdN a R hR (-z) y₁ hnz1 hnz2 o₁ _ (cfr _ _ _ _ _) fun j α β => ?_).trans
      (mono (mono (by linarith) p3) pu)
    exact (hFG j).2.2.2 R hR2 |>.2.2 (endp j₀ b) i₀ α β hy₁
  have hc0 : 0 ≤ c := by positivity
  have key := point_est (by linarith : (1 : ℝ) ≤ R) X (cfr _ _ _ _ _) (cfr _ _ _ _ _) (cfr _ _ _ _ _)
    ((cline_Gcirc X a d).1 R hR z hz0) ((cline_Ncirc X d).1 R hR z hz0) ((cline_Ncirc X a).1 R hR (-z) hnz0)
    hc0 (by norm_num : (0 : ℝ) ≤ 4) p2 p3 p3 hr₂ hr₁ b3 b2 b1 e3 e2 e1
  refine (le_of_eq_of_le (by rfl) key).trans (le_of_eq ?_)
  field_simp

end YMFlow.M3.Proofs.Annulus
