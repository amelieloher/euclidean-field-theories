module

public import YMFlow.M3.Proofs.Annulus.GMainPt

/-!
# l.annulus, helper: the ghost loop at one configuration for general lines (B:976-982)

`gen_pt`: as `gmain_pt`, for three families of lattice kernels which agree in transport frames with continuum lines
of degrees `-m₃, -m₂, -m₁` up to remainders with the bounds `BdR (-(m+2)+2j) 1` on the annuli (l.kernels (i),
l.insert).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

/-- The continuum loop of three line families at the separation `z`. -/
def gGen (L3 : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N) (L2 L1 : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N)
    (R : ℝ) (a d : Dir) (z : Dir → ℝ) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ γ, ∑ ε, L3 a d t R z γ ε * Matrix.trace (Cm N γ * L2 d t R z * Cm N ε * L1 a t R (-z))

/-- **The ghost loop at one configuration, general lines.** -/
theorem gen_pt (X : Lie N) {m3 m2 m1 : ℕ}
    (K3 : ℝ → TKer N (Link ℤ) (Link ℤ)) (K2 K1 : ℝ → TKer N (Pt ℤ) (Link ℤ))
    (L3 : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N) (L2 L1 : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N)
    (hL3 : ∀ a d, CLine m3 (L3 a d)) (hL2 : ∀ d, CLine m2 (L2 d)) (hL1 : ∀ a, CLine m1 (L1 a))
    (F3 : ℝ → Fin 3 → Dir → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (F2 F1 : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hF3 : ∀ (j : Fin 3) a d α β, BdR (OA (1 / 8) 8) (-((m3 : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun R => F3 R j a d α β))
    (hF2 : ∀ (j : Fin 3) d α β, BdR (OA (1 / 8) 8) (-((m2 : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1 (fun R => F2 R j d α β))
    (hF1 : ∀ (j : Fin 3) a α β, BdR (OA (1 / 8) 8) (-((m1 : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1 (fun R => F1 R j a α β))
    (hA3 : ∀ R, 32 ≤ R → ∀ (j : Fin 3) (e e' : Link ℤ) α β, 1 ≤ enorm4 (midpt e - midpt e') →
      taylorCoeff j (fun t => ((K3 R).frame X linkSites linkSites t e e' - L3 e.2 e'.2 t R (midpt e - midpt e')) α β) =
        F3 R j e.2 e'.2 α β (midpt e - midpt e'))
    (hA2 : ∀ R, 32 ≤ R → ∀ (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) α β, 1 ≤ enorm4 (ptR x - midpt e') →
      taylorCoeff j (fun t => ((K2 R).frame X ptSites linkSites t x e' - L2 e'.2 t R (ptR x - midpt e')) α β) =
        F2 R j e'.2 α β (ptR x - midpt e'))
    (hA1 : ∀ R, 32 ≤ R → ∀ (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) α β, 1 ≤ enorm4 (ptR x - midpt e') →
      taylorCoeff j (fun t => ((K1 R).frame X ptSites linkSites t x e' - L1 e'.2 t R (ptR x - midpt e')) α β) =
        F1 R j e'.2 α β (ptR x - midpt e')) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      R / 4 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 4 * R →
      |tT (gLoop X (K1 R) (K2 R) (K3 R) a d b' b v) 2 -
        taylorCoeff 2 (gGen L3 L2 L1 R a d (midpt ((0 : Pt ℤ), a) - midpt (v, d)))| ≤
        C * ((R ^ m3)⁻¹ * (R ^ m2)⁻¹ * (R ^ m1)⁻¹) * R⁻¹ * R ^ 4 := by
  obtain ⟨cG, hcG0, hcG⟩ := unif (ι := Dir × Dir) (P := fun ad C => ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R,
      MR R (tM fun t => L3 ad.1 ad.2 t R y) ≤ C * (R ^ m3)⁻¹) (fun ad => mr_line (hL3 ad.1 ad.2))
    (fun _ C C' h hP R hR y hy => (hP R hR y hy).trans (mul_le_mul_of_nonneg_right h (by positivity)))
  obtain ⟨c2, hc20, hc2⟩ := unif (ι := Dir) (P := fun a C => ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R,
      MR R (tM fun t => L2 a t R y) ≤ C * (R ^ m2)⁻¹) (fun a => mr_line (hL2 a))
    (fun _ C C' h hP R hR y hy => (hP R hR y hy).trans (mul_le_mul_of_nonneg_right h (by positivity)))
  obtain ⟨c1, hc10, hc1⟩ := unif (ι := Dir) (P := fun a C => ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R,
      MR R (tM fun t => L1 a t R y) ≤ C * (R ^ m1)⁻¹) (fun a => mr_line (hL1 a))
    (fun _ C C' h hP R hR y hy => (hP R hR y hy).trans (mul_le_mul_of_nonneg_right h (by positivity)))
  obtain ⟨dG, hdG0, hdG⟩ := unif (ι := Dir × Dir) (P := fun ad C => ∀ R, 32 ≤ R → ∀ y y' : Dir → ℝ,
      R / 4 ≤ enorm4 y → enorm4 y ≤ 4 * R → ‖y' - y‖ ≤ 1 → ∀ F : ℝ → LieEnd N, Lib.Taylor.SmoothM F →
      (∀ (j : Fin 3) α β, taylorCoeff j (fun t => (F t - L3 ad.1 ad.2 t R y') α β) = F3 R j ad.1 ad.2 α β y') →
      MR R (tM F - tM fun t => L3 ad.1 ad.2 t R y) ≤ C * (R ^ m3)⁻¹ * R⁻¹)
    (fun ad => mr_close_R (hL3 ad.1 ad.2) (Fn := fun R j α β => F3 R j ad.1 ad.2 α β)
      (fun j α β => hF3 j ad.1 ad.2 α β))
    (fun _ C C' h hP R hR y y' h1 h2 h3 F hc hag => (hP R hR y y' h1 h2 h3 F hc hag).trans
      (by have : 0 < R := by linarith
          gcongr))
  obtain ⟨d2, hd20, hd2⟩ := unif (ι := Dir) (P := fun a C => ∀ R, 32 ≤ R → ∀ y y' : Dir → ℝ,
      R / 4 ≤ enorm4 y → enorm4 y ≤ 4 * R → ‖y' - y‖ ≤ 1 → ∀ F : ℝ → LieEnd N, Lib.Taylor.SmoothM F →
      (∀ (j : Fin 3) α β, taylorCoeff j (fun t => (F t - L2 a t R y') α β) = F2 R j a α β y') →
      MR R (tM F - tM fun t => L2 a t R y) ≤ C * (R ^ m2)⁻¹ * R⁻¹)
    (fun a => mr_close_R (hL2 a) (Fn := fun R j α β => F2 R j a α β) (fun j α β => hF2 j a α β))
    (fun _ C C' h hP R hR y y' h1 h2 h3 F hc hag => (hP R hR y y' h1 h2 h3 F hc hag).trans
      (by have : 0 < R := by linarith
          gcongr))
  obtain ⟨d1, hd10, hd1⟩ := unif (ι := Dir) (P := fun a C => ∀ R, 32 ≤ R → ∀ y y' : Dir → ℝ,
      R / 4 ≤ enorm4 y → enorm4 y ≤ 4 * R → ‖y' - y‖ ≤ 1 → ∀ F : ℝ → LieEnd N, Lib.Taylor.SmoothM F →
      (∀ (j : Fin 3) α β, taylorCoeff j (fun t => (F t - L1 a t R y') α β) = F1 R j a α β y') →
      MR R (tM F - tM fun t => L1 a t R y) ≤ C * (R ^ m1)⁻¹ * R⁻¹)
    (fun a => mr_close_R (hL1 a) (Fn := fun R j α β => F1 R j a α β) (fun j α β => hF1 j a α β))
    (fun _ C C' h hP R hR y y' h1 h2 h3 F hc hag => (hP R hR y y' h1 h2 h3 F hc hag).trans
      (by have : 0 < R := by linarith
          gcongr))
  set c := cG + c2 + c1 + dG + d2 + d1
  refine ⟨(Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (7 * ((2 * KX X * (4 + 4 ^ 2) + 1) * c) ^ 3),
    by have := KC_nonneg N; have := KX_nonneg X; positivity, fun R hR a d b' b v hz1 hz2 => ?_⟩
  have hR0 : 0 < R := by linarith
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
  have pu : 0 ≤ R⁻¹ := by positivity
  have b3 : MR R (tM fun t => L3 a d t R z) ≤ c * (R ^ m3)⁻¹ :=
    (hcG (a, d) R hR z hzO).trans (mono (by linarith) (by positivity))
  have b2 : MR R (tM fun t => L2 d t R z) ≤ c * (R ^ m2)⁻¹ :=
    (hc2 d R hR z hzO).trans (mono (by linarith) (by positivity))
  have b1 : MR R (tM fun t => L1 a t R (-z)) ≤ c * (R ^ m1)⁻¹ :=
    (hc1 a R hR (-z) hnzO).trans (mono (by linarith) (by positivity))
  have e3 : MR R (tM (fun t => (K3 R).frame X linkSites linkSites t i₀ j₀) - tM fun t => L3 a d t R z) ≤
      c * (R ^ m3)⁻¹ * R⁻¹ := by
    refine (hdG (a, d) R hR z z hz1 hz2 (by simp) _ (cfr _ _ _ _ _) fun j α β => ?_).trans
      (mono (mono (by linarith) (by positivity)) pu)
    exact hA3 R hR j i₀ j₀ α β hz1'
  have e2 : MR R (tM (fun t => (K2 R).frame X ptSites linkSites t (endp i₀ b') j₀) -
      tM fun t => L2 d t R z) ≤ c * (R ^ m2)⁻¹ * R⁻¹ := by
    refine (hd2 d R hR z y₂ hz1 hz2 o₂ _ (cfr _ _ _ _ _) fun j α β => ?_).trans
      (mono (mono (by linarith) (by positivity)) pu)
    exact hA2 R hR j (endp i₀ b') j₀ α β hy₂
  have e1 : MR R (tM (fun t => (K1 R).frame X ptSites linkSites t (endp j₀ b) i₀) -
      tM fun t => L1 a t R (-z)) ≤ c * (R ^ m1)⁻¹ * R⁻¹ := by
    refine (hd1 a R hR (-z) y₁ hnz1 hnz2 o₁ _ (cfr _ _ _ _ _) fun j α β => ?_).trans
      (mono (mono (by linarith) (by positivity)) pu)
    exact hA1 R hR j (endp j₀ b) i₀ α β hy₁
  have hc0 : 0 ≤ c := by positivity
  exact point_est (by linarith : (1 : ℝ) ≤ R) X (cfr _ _ _ _ _) (cfr _ _ _ _ _) (cfr _ _ _ _ _)
    ((hL3 a d).1 R hR z hz0) ((hL2 d).1 R hR z hz0) ((hL1 a).1 R hR (-z) hnz0)
    hc0 (by norm_num : (0 : ℝ) ≤ 4) (by positivity) (by positivity) (by positivity) hr₂ hr₁ b3 b2 b1 e3 e2 e1

end YMFlow.M3.Proofs.Annulus
