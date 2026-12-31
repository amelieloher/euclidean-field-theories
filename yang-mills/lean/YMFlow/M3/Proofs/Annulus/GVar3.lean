module

public import YMFlow.M3.Proofs.Annulus.GGenSum
public import YMFlow.M3.Proofs.Annulus.VarData

/-!
# l.annulus, helper: the ghost graph with the varied line `𝒢` (B:952-955, B:976-986)

`ghost_cutoff_G`: a weight `ψ` on the ghost graph is the cutoff of its line `𝒢` (so the third placements of
`∂ℱ^{χ_R}[𝒢̇,·]` and `∂ℱ^1[χ_R𝒢̇,·]` cancel); `gen_ghost`: a ghost graph with weight `1` whose loops are close to a
continuum integrand on the annulus is its integral up to `C R⁻¹`; `ghost3`: the ghost graph with `𝒢^χ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)
open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ}

lemma coefProd_smul5 (f g h k l : Fin 3 → ℝ) (c : ℝ) (n : ℕ) :
    coefProd ![f, g, h, k, c • l] n = c * coefProd ![f, g, h, k, l] n := by
  unfold coefProd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · simp [Fin.prod_univ_five]
    ring
  · rw [mul_zero]

/-- **A weight on the ghost graph is the cutoff of its line `𝒢`.** -/
lemma ghost_cutoff_G (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ))
    (n : Fin 3) :
    (oneLatticeG X).ghostGraph ψ N₁.labGF N₂.labGF G.labFF n =
      (oneLatticeG X).ghostGraph (fun _ => 1) N₁.labGF N₂.labGF (G.cutoff linkSites linkSites ψ).labFF n := by
  unfold LoopGauge.ghostGraph
  congr 1
  funext p
  unfold LoopGauge.ghostSummand
  have h : (fun m => (G.cutoff linkSites linkSites ψ).labFF m ((oneLatticeG X).cell p.1) p.2.1) =
      ψ ((oneLatticeG X).pos ((oneLatticeG X).cell p.1) - (oneLatticeG X).pos p.2.1) •
        fun m => G.labFF m ((oneLatticeG X).cell p.1) p.2.1 := by
    funext m; rfl
  simp only
  rw [h, coefProd_smul5, one_mul]

lemma gGen_eq {L3 : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N} {L2 L1 : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N}
    {m3 m2 m1 : ℕ} {a d : Dir} (hL3 : CLine m3 (L3 a d)) (hL2 : CLine m2 (L2 d))
    (hL1 : CLine m1 (fun t R y => L1 a t R (-y))) {R : ℝ} (hR : 32 ≤ R) {y : Dir → ℝ} (hy : y ≠ 0) :
    taylorCoeff 2 (gGen L3 L2 L1 R a d y) =
      loopT (tM fun t => L3 a d t R y) (tM fun t => L2 d t R y) (tM fun t => L1 a t R (-y)) 2 := by
  have := tT_loop (hL3.1 R hR y hy) (hL2.1 R hR y hy) (hL1.1 R hR y hy)
  rw [← this]; rfl

/-- The continuum loop has the bounds of the product of its lines. -/
lemma bdR_gGen {L3 : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N} {L2 L1 : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N}
    {m3 m2 m1 : ℕ} {a d : Dir} (hL3 : CLine m3 (L3 a d)) (hL2 : CLine m2 (L2 d))
    (hL1 : CLine m1 (fun t R y => L1 a t R (-y))) :
    BdR (OA (1 / 8) 8) (-((m3 : ℤ) + m2 + m1) + 4) 0 (fun R y => taylorCoeff 2 (gGen L3 L2 L1 R a d y)) := by
  have hL := bdT_loopT isOpen_OA' (fun α β => bdT_line hL3 α β) (fun α β => bdT_line hL2 α β)
    (fun α β => bdT_line hL1 α β)
  refine ((hL 2).of_eq (e' := -((m3 : ℤ) + m2 + m1) + 4) (by simp; ring)).congr fun R hR y hy => ?_
  have hy0 : y ≠ 0 := ne_zero_of_enorm4 ((by positivity : (0 : ℝ) < 1 / 8 * R).trans hy.1)
  exact (gGen_eq hL3 hL2 hL1 hR hy0).symm

/-- **A ghost graph with weight `1` close to a continuum integrand on the annulus.** -/
theorem gen_ghost (X : Lie N) (K3 : ℝ → TKer N (Link ℤ) (Link ℤ)) (K2 K1 : ℝ → TKer N (Pt ℤ) (Link ℤ))
    (hc3 : ∀ R, 32 ≤ R → (K3 R).CommColourX X) (hc2 : ∀ R, 32 ≤ R → (K2 R).CommColourX X)
    (f : Dir → Dir → ℝ → (Dir → ℝ) → ℝ) (hf : ∀ a d, BdR (OA (1 / 8) 8) (-4) 0 (f a d))
    (hfs : ∀ a d R, 32 ≤ R → ∀ y, f a d R y ≠ 0 → R / 2 ≤ enorm4 y ∧ enorm4 y ≤ 3 * R)
    (hls : ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ), tT (gLoop X (K1 R) (K2 R) (K3 R) a d b' b v) 2 ≠ 0 →
      R / 2 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ∧ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 3 * R)
    (hpt : ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      R / 2 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 3 * R →
      |tT (gLoop X (K1 R) (K2 R) (K3 R) a d b' b v) 2 - f a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d))| ≤
        C * (R ^ 5)⁻¹) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (K1 R).labGF (K2 R).labGF (K3 R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (fun _ => 1) (K1 R).labGF (K2 R).labGF (K3 R).labFF 2 -
        ∑ s : Dir × Dir × Bool × Bool, ∫ y, f s.1 s.2.1 R y| ≤ C * R⁻¹ := by
  obtain ⟨Cp, hCp0, hCp⟩ := hpt
  obtain ⟨C₂, hC₂0, hC₂⟩ := unif (ι := Dir × Dir) (P := fun ad C => ∀ R, 32 ≤ R → ∀ a' d' : Dir,
      |∑' v : Pt ℤ, f ad.1 ad.2 R (midpt ((0 : Pt ℤ), a') - midpt (v, d')) - ∫ y, f ad.1 ad.2 R y| ≤ C * R⁻¹)
    (fun ad => lat_int_v (hf ad.1 ad.2) (hfs ad.1 ad.2))
    (fun _ C C' h hP R hR a' d' => (hP R hR a' d').trans (mul_le_mul_of_nonneg_right h (by
      have : 0 < R := by linarith
      positivity)))
  refine ⟨64 * (4096 * Cp + C₂), by positivity, fun R hR hs => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨-, hsplit⟩ := ghost_split X (fun _ => 1) (K1 R) (K2 R) (K3 R) (hc2 R hR) (hc3 R hR) 2 hs
  have eG : (oneLatticeG X).ghostGraph (fun _ => 1) (K1 R).labGF (K2 R).labGF (K3 R).labFF 2 =
      ∑' p, (oneLatticeG X).ghostSummand (fun _ => 1) (K1 R).labGF (K2 R).labGF (K3 R).labFF 2 p := rfl
  rw [eG, hsplit, ← Finset.sum_sub_distrib]
  have hb : ∀ s : Dir × Dir × Bool × Bool,
      |∑' v : Pt ℤ, (fun _ => (1 : ℝ)) (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) *
          tT (gLoop X (K1 R) (K2 R) (K3 R) s.1 s.2.1 s.2.2.1 s.2.2.2 v) 2 -
        ∫ y, f s.1 s.2.1 R y| ≤ (4096 * Cp + C₂) * R⁻¹ := fun s => by
    simp only [one_mul]
    have h1 := sum_close (A := fun v => tT (gLoop X (K1 R) (K2 R) (K3 R) s.1 s.2.1 s.2.2.1 s.2.2.2 v) 2)
      (B := fun v => f s.1 s.2.1 R (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1))) (by positivity : (0 : ℝ) ≤ 3 * R)
      (by positivity : 0 ≤ Cp * (R ^ 5)⁻¹) s.1 s.2.1
      (fun v hv => (hls R hR s.1 s.2.1 s.2.2.1 s.2.2.2 v hv).2) (fun v hv => (hfs s.1 s.2.1 R hR _ hv).2)
      (fun v hv => by
        by_cases h0 : R / 2 ≤ enorm4 (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1))
        · exact hCp R hR s.1 s.2.1 s.2.2.1 s.2.2.2 v h0 hv
        · have hA : tT (gLoop X (K1 R) (K2 R) (K3 R) s.1 s.2.1 s.2.2.1 s.2.2.2 v) 2 = 0 := by
            by_contra h; exact h0 (hls R hR s.1 s.2.1 s.2.2.1 s.2.2.2 v h).1
          have hB : f s.1 s.2.1 R (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) = 0 := by
            by_contra h; exact h0 (hfs s.1 s.2.1 R hR _ h).1
          simp only [hA, hB, sub_zero, abs_zero]; positivity)
    have h2 := hC₂ (s.1, s.2.1) R hR s.1 s.2.1
    have h3 : (2 * (3 * R) + 1) ^ 4 * (Cp * (R ^ 5)⁻¹) ≤ 4096 * Cp * R⁻¹ := by
      have h8 : (2 * (3 * R) + 1) ^ 4 ≤ (8 * R) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      calc (2 * (3 * R) + 1) ^ 4 * (Cp * (R ^ 5)⁻¹) ≤ (8 * R) ^ 4 * (Cp * (R ^ 5)⁻¹) := by gcongr
        _ = 4096 * Cp * R⁻¹ := by field_simp; ring
    have := abs_sub_le (∑' v, tT (gLoop X (K1 R) (K2 R) (K3 R) s.1 s.2.1 s.2.2.1 s.2.2.2 v) 2)
      (∑' v : Pt ℤ, f s.1 s.2.1 R (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1))) (∫ y, f s.1 s.2.1 R y)
    have e : (4096 * Cp + C₂) * R⁻¹ = 4096 * Cp * R⁻¹ + C₂ * R⁻¹ := by ring
    rw [e]
    linarith
  calc |∑ s : Dir × Dir × Bool × Bool, _| ≤ ∑ _s : Dir × Dir × Bool × Bool, (4096 * Cp + C₂) * R⁻¹ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hb s)
    _ = 64 * (4096 * Cp + C₂) * R⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        rw [show Fintype.card Dir = 4 from rfl]
        push_cast
        ring

lemma tT_zero2 : tT (fun _ : ℝ => (0 : ℝ)) 2 = 0 := YMFlow.Lib.Taylor.taylorCoeff_zero_fun 2

lemma int_of_bdR {e : ℤ} {F : ℝ → (Dir → ℝ) → ℝ} (hf : BdR (OA (1 / 8) 8) e 0 F) {R : ℝ} (hR : 32 ≤ R)
    (hs : ∀ y, F R y ≠ 0 → R / 2 ≤ enorm4 y ∧ enorm4 y ≤ 3 * R) : Integrable (F R) := by
  obtain ⟨C, -, hC⟩ := hf
  have hR0 : 0 < R := by linarith
  have hts : tsupport (F R) ⊆ OA (1 / 8) 8 R := by
    refine (closure_minimal (fun y hy => hs y hy) (isClosed_ann (R / 2) (3 * R))).trans ?_
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcd := ((hC R hR).global (by positivity) hts).1
  refine hcd.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall 0 (3 * R)) fun y hy => ?_)
  by_contra h
  have := (hs y h).2
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  linarith [YMFlow.Lib.Poly.norm_le_enorm4 y]

lemma sum_s_eq (g : Dir → Dir → ℝ) : ∑ s : Dir × Dir × Bool × Bool, g s.1 s.2.1 = 4 * ∑ a, ∑ d, g a d := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  norm_num

lemma GchiCirc_zero {X : Lie N} {R : ℝ} {y : Dir → ℝ} (h : chiBr χ R 1 y = 0) (t : ℝ) (a d : Dir) :
    GchiCirc χ X t R a d y = 0 := by
  simp only [GchiCirc, h, zero_div, zero_smul, smul_zero]

/-- **The ghost graph with the line `𝒢^χ`** (B:952-955): for `R ≥ 32`,
`|½·ghostGraph(1, 𝒩_R, 𝒩_R, 𝒢^χ) - ∫𝔑_x(N̊*_R, G̊^χ, N̊_R)| ≤ C R⁻¹`. -/
theorem ghost3 (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (X : Lie N)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) {FI : FGIns N}
    (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β)) {Cd : ℕ → ℝ} (hb : InsBd FI Cd)
    (hI : ∀ R, 32 ≤ R → InsAgree χ X FI R) (hA : ∀ R, 32 ≤ R → InsSupp χ X R) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (M3.nOf X (S R)).labGF
        (M3.nOf X (S R)).labGF (GchiKer χ X R).labFF 2 p|) →
      |(1 / 2 : ℝ) * (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
          (GchiKer χ X R).labFF 2 -
        ∫ y, Ngraph y (fun t => NcircStar X t R) (fun t => GchiCirc χ X t R) (fun t => Ncirc X t R)| ≤ C * R⁻¹ := by
  set L3 : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N := fun a d t R y => GchiCirc χ X t R a d y with hL3
  set Ln : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N := fun a t R y => Ncirc X t R a y with hLn
  have cl3 : ∀ a d, CLine 2 (L3 a d) := fun a d =>
    cline_of (fun t R w hR _ => GchiCirc_scale χ X t hR a d w) fun R _ _ hp => sm_GchiCirc hχ.1 X R a d hp
  choose FG FS FN hFG using hF.2.1
  have hF3 : ∀ (j : Fin 3) a d α β, BdR (OA (1 / 8) 8) (-(((2 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun R => FI R j a d α β) := fun j a d α β =>
    ((BdR.global (e := -4 + 2 * ((j : ℕ) : ℤ))
      (fun R _ => (hcd R j a d α β).of_le (WithTop.coe_le_coe.2 le_top))
      (fun q R hR z => by have := hb q R (by linarith) j a d α β z; push_cast; exact this) (1 / 8) 8).mono
      le_rfl (Nat.zero_le 1)).of_eq (by push_cast; ring)
  have hF2 : ∀ (j : Fin 3) d α β, BdR (OA (1 / 8) 8) (-(((3 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FN j d α β) := fun j d α β =>
    (BdR.fund ((hFG j).2.2.1 d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  have hA3 : ∀ R, 32 ≤ R → ∀ (j : Fin 3) (e e' : Link ℤ) α β, 1 ≤ enorm4 (midpt e - midpt e') →
      taylorCoeff j (fun t => ((GchiKer χ X R).frame X linkSites linkSites t e e' -
        L3 e.2 e'.2 t R (midpt e - midpt e')) α β) = FI R j e.2 e'.2 α β (midpt e - midpt e') :=
    fun R hR j e e' α β h1 => by
      have hz : midpt e - midpt e' ≠ 0 := ne_zero_of_enorm4 (by linarith)
      have := hI R hR j e e' α β
      simpa only [extZero, hz, if_false] using this
  have hA2 : ∀ R, 32 ≤ R → ∀ (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) α β, 1 ≤ enorm4 (ptR x - midpt e') →
      taylorCoeff j (fun t => ((M3.nOf X (S R)).frame X ptSites linkSites t x e' -
        Ln e'.2 t R (ptR x - midpt e')) α β) = FN j e'.2 α β (ptR x - midpt e') :=
    fun R hR j x e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.2.2 x e' α β h1
  obtain ⟨Cp, hCp0, hCp⟩ := gen_pt X (m3 := 2) (m2 := 3) (m1 := 3) (fun R => GchiKer χ X R)
    (fun R => M3.nOf X (S R)) (fun R => M3.nOf X (S R)) L3 Ln Ln cl3 (fun d => cline_Ncirc X d)
    (fun a => cline_Ncirc X a) FI (fun _ => FN) (fun _ => FN) hF3 hF2 hF2 hA3 hA2 hA2
  set f : Dir → Dir → ℝ → (Dir → ℝ) → ℝ := fun a d R y => taylorCoeff 2 (gGen L3 Ln Ln R a d y) with hf
  have hfb : ∀ a d, BdR (OA (1 / 8) 8) (-4) 0 (f a d) := fun a d =>
    (bdR_gGen (L1 := Ln) (cl3 a d) (cline_Ncirc X d) (cline_Ncirc_neg X a)).of_eq (by norm_num)
  have hfs : ∀ a d R, 32 ≤ R → ∀ y, f a d R y ≠ 0 → R / 2 ≤ enorm4 y ∧ enorm4 y ≤ 3 * R := by
    intro a d R hR y hy
    by_contra hc
    apply hy
    have h0 : chiBr χ R 1 y = 0 := by
      by_contra h
      have := chiBr_supp hχ (by linarith) h
      exact hc ⟨by linarith, by linarith⟩
    have e0 : gGen L3 Ln Ln R a d y = fun _ => 0 := funext fun t => by
      simp only [gGen, L3, GchiCirc_zero h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
    simp only [f, e0]
    exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun 2
  have hls : ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      tT (gLoop X (M3.nOf X (S R)) (M3.nOf X (S R)) (GchiKer χ X R) a d b' b v) 2 ≠ 0 →
      R / 2 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ∧
        enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 3 * R := by
    intro R hR a d b' b v hv
    by_contra hc
    apply hv
    have hz : ∀ n, GchiKer χ X R n ((0 : Pt ℤ), a) (v, d) = 0 := fun n => by
      refine GchiKer_zero (hA R hR) ?_
      by_cases h1 : R / 2 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))
      · right
        have : ¬enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 3 * R := fun h2 => hc ⟨h1, h2⟩
        linarith
      · left; linarith
    rw [gLoop_zero X _ _ _ a d b' b v hz]
    exact tT_zero2
  have hc2 : ∀ R, 32 ≤ R → (M3.nOf X (S R)).CommColourX X := fun R hR => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCS, -⟩ := hF.1 R (by linarith)
    exact commColourX_mul_gen (YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCS) (commColourX_adj X)
  obtain ⟨C, hC0, hC⟩ := gen_ghost X (fun R => GchiKer χ X R) (fun R => M3.nOf X (S R))
    (fun R => M3.nOf X (S R)) (fun R _ => commColourX_GchiKer χ X R) hc2 f hfb hfs hls
    ⟨Cp, hCp0, fun R hR a d b' b v h1 h2 => (hCp R hR a d b' b v (by linarith) (by linarith)).trans (le_of_eq (by
      have : 0 < R := by linarith
      field_simp))⟩
  refine ⟨C, hC0, fun R hR hs => ?_⟩
  have hint : ∀ a d, Integrable (f a d R) := fun a d => int_of_bdR (hfb a d) hR (hfs a d R hR)
  have eI : ∫ y, Ngraph y (fun t => NcircStar X t R) (fun t => GchiCirc χ X t R) (fun t => Ncirc X t R) =
      (1 / 2 : ℝ) * ∑ s : Dir × Dir × Bool × Bool, ∫ y, f s.1 s.2.1 R y := by
    have e1 : (fun y => Ngraph y (fun t => NcircStar X t R) (fun t => GchiCirc χ X t R) (fun t => Ncirc X t R)) =
        fun y => 2 * ∑ a, ∑ d, f a d R y := by
      funext y
      simp only [f]
      rw [gGen_ident]
      congr 1
      funext t i y
      exact (Ncirc_neg_T X t R i y).symm
    rw [e1, integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d,
      sum_s_eq (fun a d => ∫ y, f a d R y)]
    simp only [integral_finsetSum _ fun d _ => hint _ d]
    ring
  rw [eI, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := hC R hR hs
  have : 0 ≤ C * R⁻¹ := by
    have : 0 < R := by linarith
    positivity
  linarith

end YMFlow.M3.Proofs.Annulus
