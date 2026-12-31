module

public import YMFlow.M3.Proofs.Annulus.GDot2

/-!
# l.annulus, helper: the ghost placements of `𝒩̇`, the estimates (B:952-955)

`dot_loop1`, `dot_loop2`: the loops with `𝒩̇` at one slot are `O(R⁻⁴)` on the annulus (`gen_pt` with the line
`D^{(2)}𝒮̇` and remainder `0`, `tc_Ndot`); `dot1`, `dot2`: the differences of the ghost graphs of `∂ℱ^{χ_R}[·,𝒩̇]`
and `∂ℱ^1[·,χ_R𝒩̇]` at the first and the second slot are `O(R⁻¹)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ} {χ : ℝ → ℝ}

lemma bdR_zero {e : ℤ} {k : ℕ} : BdR (OA (1 / 8) 8) e k (fun _ (_ : Dir → ℝ) => (0 : ℝ)) :=
  ⟨0, le_rfl, fun R _ => ⟨isOpen_OA _ _ R, by simp, contDiffOn_const, fun p _ q _ => by simp⟩⟩

lemma val_unif {g : Dir → Dir → ℝ → (Dir → ℝ) → ℝ} (hg : ∀ a d, BdR (OA (1 / 8) 8) (-4) 0 (g a d)) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ a d, ∀ y ∈ OA (1 / 8) 8 R, |g a d R y| ≤ C * (R ^ 4)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := unif (ι := Dir × Dir) (P := fun ad C => ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R,
      |g ad.1 ad.2 R y| ≤ C * (R ^ 4)⁻¹)
    (fun ad => by
      obtain ⟨C, hC0, hC⟩ := (hg ad.1 ad.2).val
      exact ⟨C, hC0, fun R hR y hy => (hC R hR y hy).trans (le_of_eq (by
        rw [pow_zero, mul_one, zpow_neg, zpow_ofNat]))⟩)
    (fun _ C C' h hP R hR y hy => (hP R hR y hy).trans (mul_le_mul_of_nonneg_right h (by
      have : 0 < R := by linarith
      positivity)))
  exact ⟨C, hC0, fun R hR a d y hy => hC (a, d) R hR y hy⟩

/-- A loop `O(R⁻⁵)`-close to a continuum loop of order `R⁻⁴` is `O(R⁻⁴)`. -/
lemma loop_bd {L : ℝ → Dir → Dir → Bool → Bool → Pt ℤ → ℝ} {g : Dir → Dir → ℝ → (Dir → ℝ) → ℝ}
    (hg : ∀ a d, BdR (OA (1 / 8) 8) (-4) 0 (g a d))
    (hc : ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      R / 4 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 4 * R →
      |L R a d b' b v - g a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d))| ≤
        C * ((R ^ 2)⁻¹ * (R ^ 3)⁻¹ * (R ^ 3)⁻¹) * R⁻¹ * R ^ 4) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      R / 4 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 4 * R →
      |L R a d b' b v| ≤ C * (R ^ 4)⁻¹ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hc
  obtain ⟨C₂, hC₂0, hC₂⟩ := val_unif hg
  refine ⟨C₁ + C₂, by positivity, fun R hR a d b' b v h1 h2 => ?_⟩
  have hR0 : 0 < R := by linarith
  have e1 := hC₁ R hR a d b' b v h1 h2
  have e2 := hC₂ R hR a d (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ⟨by linarith, by linarith⟩
  have e3 : C₁ * ((R ^ 2)⁻¹ * (R ^ 3)⁻¹ * (R ^ 3)⁻¹) * R⁻¹ * R ^ 4 ≤ C₁ * (R ^ 4)⁻¹ := by
    have : C₁ * ((R ^ 2)⁻¹ * (R ^ 3)⁻¹ * (R ^ 3)⁻¹) * R⁻¹ * R ^ 4 = C₁ * (R ^ 4)⁻¹ * R⁻¹ := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have := abs_sub_abs_le_abs_sub (L R a d b' b v) (g a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d)))
  have e4 : (C₁ + C₂) * (R ^ 4)⁻¹ = C₁ * (R ^ 4)⁻¹ + C₂ * (R ^ 4)⁻¹ := by ring
  rw [e4]
  linarith

/-- **The loops with `𝒩̇` at the first slot.** -/
lemma dot_loop1 {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (X : Lie N) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      R / 4 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 4 * R →
      |tT (gLoop X (M3.NdotKer X) (M3.nOf X (S R)) (G R) a d b' b v) 2| ≤ C * (R ^ 4)⁻¹ := by
  choose FG FS FN hFG using hF.2.1
  have hF3 : ∀ (j : Fin 3) a d α β, BdR (OA (1 / 8) 8) (-(((2 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FG j a d α β) := fun j a d α β =>
    (BdR.fund ((hFG j).1 a d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  have hF2 : ∀ (j : Fin 3) d α β, BdR (OA (1 / 8) 8) (-(((3 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FN j d α β) := fun j d α β =>
    (BdR.fund ((hFG j).2.2.1 d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  have hc := gen_pt X (m3 := 2) (m2 := 3) (m1 := 3) G (fun R => M3.nOf X (S R)) (fun _ => M3.NdotKer X)
    (fun a d t R y => Gcirc X t R a d y) (fun a t R y => Ncirc X t R a y) (fun a t _ y => Ndc X t a y)
    (fun a d => cline_Gcirc X a d) (fun d => cline_Ncirc X d) (fun a => cline_Ndc X a)
    (fun _ => FG) (fun _ => FN) (fun _ _ _ _ _ _ => 0) hF3 hF2 (fun _ _ _ _ => bdR_zero)
    (fun R hR j e e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.1 e e' α β h1)
    (fun R hR j x e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.2.2 x e' α β h1)
    (fun _ _ j x e' α β h1 => tc_Ndot hF j x e' α β h1)
  exact loop_bd (fun a d => (bdR_gGen (L1 := fun a t (_ : ℝ) y => Ndc X t a y) (cline_Gcirc X a d)
    (cline_Ncirc X d) (cline_Ndc_neg X a)).of_eq (by norm_num)) hc

/-- **The loops with `𝒩̇` at the second slot.** -/
lemma dot_loop2 {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (X : Lie N) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      R / 4 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 4 * R →
      |tT (gLoop X (M3.nOf X (S R)) (M3.NdotKer X) (G R) a d b' b v) 2| ≤ C * (R ^ 4)⁻¹ := by
  choose FG FS FN hFG using hF.2.1
  have hF3 : ∀ (j : Fin 3) a d α β, BdR (OA (1 / 8) 8) (-(((2 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FG j a d α β) := fun j a d α β =>
    (BdR.fund ((hFG j).1 a d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  have hF2 : ∀ (j : Fin 3) d α β, BdR (OA (1 / 8) 8) (-(((3 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FN j d α β) := fun j d α β =>
    (BdR.fund ((hFG j).2.2.1 d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  have hc := gen_pt X (m3 := 2) (m2 := 3) (m1 := 3) G (fun _ => M3.NdotKer X) (fun R => M3.nOf X (S R))
    (fun a d t R y => Gcirc X t R a d y) (fun a t _ y => Ndc X t a y) (fun a t R y => Ncirc X t R a y)
    (fun a d => cline_Gcirc X a d) (fun d => cline_Ndc X d) (fun a => cline_Ncirc X a)
    (fun _ => FG) (fun _ _ _ _ _ _ => 0) (fun _ => FN) hF3 (fun _ _ _ _ => bdR_zero) hF2
    (fun R hR j e e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.1 e e' α β h1)
    (fun _ _ j x e' α β h1 => tc_Ndot hF j x e' α β h1)
    (fun R hR j x e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.2.2 x e' α β h1)
  exact loop_bd (fun a d => (bdR_gGen (L1 := fun a t R y => Ncirc X t R a y) (L2 := fun a t (_ : ℝ) y => Ndc X t a y)
    (cline_Gcirc X a d) (cline_Ndc X d) (cline_Ncirc_neg X a)).of_eq (by norm_num)) hc

lemma sum64 {f : Dir × Dir × Bool × Bool → ℝ} {B : ℝ} (h : ∀ s, |f s| ≤ B) : |∑ s, f s| ≤ 64 * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => h s).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  rw [show Fintype.card Dir = 4 from rfl]
  push_cast
  ring

/-- **`𝒩̇` at the first slot**: `|ghost(χ_R; 𝒩̇, 𝒩_R, 𝒢_R) - ghost(1; χ_R𝒩̇, 𝒩_R, 𝒢_R)| ≤ C R⁻¹`. -/
theorem dot1 (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (X : Lie N)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (chiR χ R) (M3.NdotKer X).labGF (M3.nOf X (S R)).labGF
        (G R).labFF 2 p|) →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1)
        ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (chiR χ R) (M3.NdotKer X).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 -
        (oneLatticeG X).ghostGraph (fun _ => 1) ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF
          (M3.nOf X (S R)).labGF (G R).labFF 2| ≤ C * R⁻¹ := by
  obtain ⟨Cb, hCb0, hCb⟩ := dot_loop1 W0 X G S hF
  obtain ⟨Lc, hLc0, hLc⟩ := chiR_lip hχ
  refine ⟨64 * (4096 * (Lc * Cb)), by positivity, fun R hR hs1 hs2 => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCG, hCS, -⟩ := hF.1 R (by linarith)
  have hN : (M3.nOf X (S R)).CommColourX X :=
    commColourX_mul_gen (YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCS) (commColourX_adj X)
  have hG : (G R).CommColourX X := YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCG
  obtain ⟨-, e1⟩ := ghost_split X (chiR χ R) (M3.NdotKer X) (M3.nOf X (S R)) (G R) hN hG 2 hs1
  obtain ⟨-, e2⟩ := ghost_split X (fun _ => 1) ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R))
    (M3.nOf X (S R)) (G R) hN hG 2 hs2
  have g1 : (oneLatticeG X).ghostGraph (chiR χ R) (M3.NdotKer X).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 =
      ∑' p, (oneLatticeG X).ghostSummand (chiR χ R) (M3.NdotKer X).labGF (M3.nOf X (S R)).labGF
        (G R).labFF 2 p := rfl
  have g2 : (oneLatticeG X).ghostGraph (fun _ => 1) ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF
      (M3.nOf X (S R)).labGF (G R).labFF 2 = ∑' p, (oneLatticeG X).ghostSummand (fun _ => 1)
        ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 p := rfl
  rw [g1, g2, e1, e2, ← Finset.sum_sub_distrib]
  rw [mul_assoc]
  refine sum64 fun s => ?_
  simp only [gLoop_cut1, tT_cmul2, one_mul]
  have ew : ∀ v : Pt ℤ, chiR χ R (ptR (endp (v, s.2.1) s.2.2.2) - midpt ((0 : Pt ℤ), s.1)) =
      chiR χ R (midpt ((0 : Pt ℤ), s.1) - ptR (endp (v, s.2.1) s.2.2.2)) := fun v => by
    rw [← chiR_neg, neg_sub]
  simp only [ew]
  exact chi_diff_sum hχ hLc0 hLc hR s.1 s.2.1 hCb0
    (fun v => by
      have : midpt ((0 : Pt ℤ), s.1) - ptR (endp (v, s.2.1) s.2.2.2) - (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) =
          -(ptR (endp (v, s.2.1) s.2.2.2) - midpt (v, s.2.1)) := by abel
      rw [this, norm_neg]; exact endp_off _ _)
    (fun v h1 h2 => hCb R hR s.1 s.2.1 s.2.2.1 s.2.2.2 v (by linarith) (by linarith))

/-- **`𝒩̇` at the second slot**: `|ghost(χ_R; 𝒩_R, 𝒩̇, 𝒢_R) - ghost(1; 𝒩_R, χ_R𝒩̇, 𝒢_R)| ≤ C R⁻¹`. -/
theorem dot2 (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (X : Lie N)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (chiR χ R) (M3.nOf X (S R)).labGF (M3.NdotKer X).labGF
        (G R).labFF 2 p|) →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (M3.nOf X (S R)).labGF
        ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (G R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (chiR χ R) (M3.nOf X (S R)).labGF (M3.NdotKer X).labGF (G R).labFF 2 -
        (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF
          ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (G R).labFF 2| ≤ C * R⁻¹ := by
  obtain ⟨Cb, hCb0, hCb⟩ := dot_loop2 W0 X G S hF
  obtain ⟨Lc, hLc0, hLc⟩ := chiR_lip hχ
  refine ⟨64 * (4096 * (Lc * Cb)), by positivity, fun R hR hs1 hs2 => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCG, -, -⟩ := hF.1 R (by linarith)
  have hD : (M3.NdotKer X).CommColourX X := commColourX_NdotKer X
  have hG : (G R).CommColourX X := YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCG
  obtain ⟨-, e1⟩ := ghost_split X (chiR χ R) (M3.nOf X (S R)) (M3.NdotKer X) (G R) hD hG 2 hs1
  obtain ⟨-, e2⟩ := ghost_split X (fun _ => 1) (M3.nOf X (S R))
    ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)) (G R) (commColourX_cutoff _ _ _ hD) hG 2 hs2
  have g1 : (oneLatticeG X).ghostGraph (chiR χ R) (M3.nOf X (S R)).labGF (M3.NdotKer X).labGF (G R).labFF 2 =
      ∑' p, (oneLatticeG X).ghostSummand (chiR χ R) (M3.nOf X (S R)).labGF (M3.NdotKer X).labGF
        (G R).labFF 2 p := rfl
  have g2 : (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF
      ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (G R).labFF 2 =
      ∑' p, (oneLatticeG X).ghostSummand (fun _ => 1) (M3.nOf X (S R)).labGF
        ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (G R).labFF 2 p := rfl
  rw [g1, g2, e1, e2, ← Finset.sum_sub_distrib]
  rw [mul_assoc]
  refine sum64 fun s => ?_
  simp only [gLoop_cut2, tT_cmul2, one_mul]
  exact chi_diff_sum hχ hLc0 hLc hR s.1 s.2.1 hCb0
    (fun v => by
      have : ptR (endp ((0 : Pt ℤ), s.1) s.2.2.1) - midpt (v, s.2.1) - (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) =
          ptR (endp ((0 : Pt ℤ), s.1) s.2.2.1) - midpt ((0 : Pt ℤ), s.1) := by abel
      rw [this]; exact endp_off _ _)
    (fun v h1 h2 => hCb R hR s.1 s.2.1 s.2.2.1 s.2.2.2 v (by linarith) (by linarith))

end YMFlow.M3.Proofs.Annulus
