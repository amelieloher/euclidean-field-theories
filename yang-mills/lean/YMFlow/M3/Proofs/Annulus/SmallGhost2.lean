module

public import YMFlow.M3.Proofs.Annulus.SmallGhost

/-!
# l.annulus, helper: the ghost graphs with `𝒩^χ` and `𝒢^χ` for `2 ≤ R ≤ 32`

The loops with `𝒩^χ` decay by `frame_far` for `|z| > 4R` and are bounded for `|z| ≤ 4R` by `n3_nchi_all`
(`small_nchi1`, `small_nchi2`); the loops with `𝒢^χ` vanish unless `R - 1 < |z| < 2R + 1` (`small_g3`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT n3)
open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

lemma near_small {Q R n0 w T : ℝ} {M0 : ℕ} (hQ : 0 ≤ Q) (hn0 : 0 ≤ n0) (hw : 0 ≤ w) (hR : 0 ≤ R) (hR' : R ≤ 32)
    (hT : |T| ≤ Q * R ^ 2 * (3 + w) ^ M0 * n0) : |T| ≤ Q * 32 ^ 2 * n0 * (3 + w) ^ M0 := by
  refine hT.trans ?_
  have h2 : R ^ 2 ≤ 32 ^ 2 := pow_le_pow_left₀ hR hR' 2
  have e : Q * R ^ 2 * (3 + w) ^ M0 * n0 = (Q * n0 * (3 + w) ^ M0) * R ^ 2 := by ring
  rw [e]
  calc (Q * n0 * (3 + w) ^ M0) * R ^ 2 ≤ (Q * n0 * (3 + w) ^ M0) * 32 ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **The ghost graph with `𝒩^χ` at the first slot is bounded for `2 ≤ R ≤ 32`.** -/
theorem small_nchi1 (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN) {Cd : ℕ → ℝ}
    (hb : InsBdN FN Cd) {Cs : ℕ → ℝ} (hs : InsNs W0 χ X Cs) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (NchiKer W0 χ X R).labGF
        (M3.nOf X (S R)).labGF (G R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (fun _ => 1) (NchiKer W0 χ X R).labGF (M3.nOf X (S R)).labGF (G R).labFF 2| ≤
        C := by
  obtain ⟨D, hD0, hD⟩ := ghost_bdd (N := N)
  obtain ⟨Q, hQ0, M0, hQ⟩ := slot1_bd hX hF
  obtain ⟨CF, hCF0, hCF⟩ := frame_far hχ W0 hX hN (M0 + 11)
  obtain ⟨n0, hn00, hn0⟩ := n3_nchi_all hχ W0 hX hN hb hs
  have hCf0 : 0 ≤ Q * CF * 3 ^ M0 * 2 ^ (M0 + 11) := by positivity
  have hCn0 : 0 ≤ 1 * (Q * 32 ^ 2 * n0) * (3 + 128) ^ M0 * (1 + 128) ^ 8 := by positivity
  set Cf := Q * CF * 3 ^ M0 * 2 ^ (M0 + 11)
  set Cn := 1 * (Q * 32 ^ 2 * n0) * (3 + 128) ^ M0 * (1 + 128) ^ 8
  refine ⟨(Cf + Cn) * D, mul_nonneg (by linarith) hD0, fun R hR hR' hsum => ?_⟩
  refine hD X _ _ _ _ (Or.inl (comm_GS hF hR)) (Cf + Cn) (by linarith) (fun a d b' b v => ?_) hsum
  have hR0 : 0 < R := by linarith
  set z := midpt ((0 : Pt ℤ), a) - midpt (v, d) with hzd
  have hw := YMFlow.Lib.Misc.enorm4_nonneg z
  have hinv : 0 ≤ ((1 + enorm4 z) ^ 8)⁻¹ := by positivity
  by_cases hfar : 4 * R < enorm4 z
  · obtain ⟨-, s2, -, -⟩ := sep_bds (ptR (endp (v, d) b) - midpt (v, d)) z (endp_off4 _ _)
    have esep : ptR (endp (v, d) b) - midpt (v, d) - z = ptR (endp (v, d) b) - midpt ((0 : Pt ℤ), a) := by
      simp only [z]; abel
    rw [esep] at s2
    have hs0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp (v, d) b) - midpt ((0 : Pt ℤ), a))
    have hn := hCF R hR (endp (v, d) b) ((0 : Pt ℤ), a) (by linarith)
    have h1 : |tT (gLoop X (NchiKer W0 χ X R) (M3.nOf X (S R)) (G R) a d b' b v) 2| ≤
        Cf * R⁻¹ * ((1 + enorm4 z) ^ 8)⁻¹ :=
      (hQ R hR _ a d b' b v _ (mul_nonneg hCF0 (inv_nonneg.2 (pow_nonneg (by linarith) _))) hn).trans
        (far_num hQ0 hCF0 hR0 (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
          (mul_nonneg hCF0 (inv_nonneg.2 (pow_nonneg (by linarith) _))))
    have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    simp only [one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hCf0 hRi).trans (by linarith)) hinv)
  · have hT := near_small hQ0 hn00 hw hR0.le hR'
      (hQ R hR _ a d b' b v n0 hn00 (fun γ β => hn0 R hR hR' _ _ γ β))
    have h1 := pt_decay (c := 1) zero_le_one (by positivity) hw (by norm_num : (0 : ℝ) ≤ 128) (by rw [abs_one]) hT
      (fun _ => by linarith)
    rw [one_mul] at h1
    simp only [one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hinv)

/-- **The ghost graph with `𝒩^χ` at the second slot is bounded for `2 ≤ R ≤ 32`.** -/
theorem small_nchi2 (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN) {Cd : ℕ → ℝ}
    (hb : InsBdN FN Cd) {Cs : ℕ → ℝ} (hs : InsNs W0 χ X Cs) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (M3.nOf X (S R)).labGF
        (NchiKer W0 χ X R).labGF (G R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (NchiKer W0 χ X R).labGF (G R).labFF 2| ≤
        C := by
  obtain ⟨D, hD0, hD⟩ := ghost_bdd (N := N)
  obtain ⟨Q, hQ0, M0, hQ⟩ := slot2_bd hX hF
  obtain ⟨CF, hCF0, hCF⟩ := frame_far hχ W0 hX hN (M0 + 11)
  obtain ⟨n0, hn00, hn0⟩ := n3_nchi_all hχ W0 hX hN hb hs
  have hCf0 : 0 ≤ Q * CF * 3 ^ M0 * 2 ^ (M0 + 11) := by positivity
  have hCn0 : 0 ≤ 1 * (Q * 32 ^ 2 * n0) * (3 + 128) ^ M0 * (1 + 128) ^ 8 := by positivity
  set Cf := Q * CF * 3 ^ M0 * 2 ^ (M0 + 11)
  set Cn := 1 * (Q * 32 ^ 2 * n0) * (3 + 128) ^ M0 * (1 + 128) ^ 8
  refine ⟨(Cf + Cn) * D, mul_nonneg (by linarith) hD0, fun R hR hR' hsum => ?_⟩
  refine hD X _ _ _ _ (Or.inr (comm_GS hF hR).1) (Cf + Cn) (by linarith) (fun a d b' b v => ?_) hsum
  have hR0 : 0 < R := by linarith
  set z := midpt ((0 : Pt ℤ), a) - midpt (v, d) with hzd
  have hw := YMFlow.Lib.Misc.enorm4_nonneg z
  have hinv : 0 ≤ ((1 + enorm4 z) ^ 8)⁻¹ := by positivity
  by_cases hfar : 4 * R < enorm4 z
  · obtain ⟨-, -, -, s2⟩ := sep_bds (ptR (endp ((0 : Pt ℤ), a) b') - midpt ((0 : Pt ℤ), a)) z (endp_off4 _ _)
    have esep : ptR (endp ((0 : Pt ℤ), a) b') - midpt ((0 : Pt ℤ), a) + z =
        ptR (endp ((0 : Pt ℤ), a) b') - midpt (v, d) := by
      simp only [z]; abel
    rw [esep] at s2
    have hs0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp ((0 : Pt ℤ), a) b') - midpt (v, d))
    have hn := hCF R hR (endp ((0 : Pt ℤ), a) b') (v, d) (by linarith)
    have h1 : |tT (gLoop X (M3.nOf X (S R)) (NchiKer W0 χ X R) (G R) a d b' b v) 2| ≤
        Cf * R⁻¹ * ((1 + enorm4 z) ^ 8)⁻¹ :=
      (hQ R hR _ a d b' b v _ (mul_nonneg hCF0 (inv_nonneg.2 (pow_nonneg (by linarith) _))) hn).trans
        (far_num hQ0 hCF0 hR0 (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
          (mul_nonneg hCF0 (inv_nonneg.2 (pow_nonneg (by linarith) _))))
    have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    simp only [one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hCf0 hRi).trans (by linarith)) hinv)
  · have hT := near_small hQ0 hn00 hw hR0.le hR'
      (hQ R hR _ a d b' b v n0 hn00 (fun γ β => hn0 R hR hR' _ _ γ β))
    have h1 := pt_decay (c := 1) zero_le_one (by positivity) hw (by norm_num : (0 : ℝ) ≤ 128) (by rw [abs_one]) hT
      (fun _ => by linarith)
    rw [one_mul] at h1
    simp only [one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hinv)

/-- **The ghost graph with `𝒢^χ` is bounded for `2 ≤ R ≤ 32`.** -/
theorem small_g3 (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) {FI : FGIns N}
    {Cd : ℕ → ℝ} (hb : InsBd FI Cd) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 → InsAgree χ X FI R → InsSupp χ X R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (M3.nOf X (S R)).labGF
        (M3.nOf X (S R)).labGF (GchiKer χ X R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
        (GchiKer χ X R).labFF 2| ≤ C := by
  obtain ⟨D, hD0, hD⟩ := ghost_bdd (N := N)
  obtain ⟨KN, hKN0, mN, hN⟩ := n3_N32 hX hF
  obtain ⟨KC, hKC0, hKC⟩ := n3_frame_Gchi hχ X hb
  have hKl := Kl_nonneg X
  have hC0 : 0 ≤ 1 * (Kl X * (KC * 33 ^ 2 * KN * KN)) * (3 + 65) ^ (4 + mN + mN) * (1 + 65) ^ 8 := by positivity
  set C := 1 * (Kl X * (KC * 33 ^ 2 * KN * KN)) * (3 + 65) ^ (4 + mN + mN) * (1 + 65) ^ 8
  refine ⟨C * D, mul_nonneg hC0 hD0, fun R hR hR' hI hA hsum => ?_⟩
  refine hD X _ _ _ _ (Or.inl ⟨(comm_GS hF hR).1, commColourX_GchiKer χ X R⟩) C hC0 (fun a d b' b v => ?_) hsum
  set z := midpt ((0 : Pt ℤ), a) - midpt (v, d) with hzd
  have hw := YMFlow.Lib.Misc.enorm4_nonneg z
  by_cases hz : enorm4 z ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 z
  · rw [gLoop_zero X _ _ _ a d b' b v (fun n => GchiKer_zero hA hz), tT_zero2, mul_zero, abs_zero]
    exact mul_nonneg hC0 (by positivity)
  · rw [not_or, not_le, not_le] at hz
    have hg : ∀ γ β, n3 (tT fun t => (GchiKer χ X R).frame X linkSites linkSites t ((0 : Pt ℤ), a) (v, d) γ β) ≤
        KC * 33 ^ 2 := fun γ β =>
      (hKC R hR hI hA _ _ γ β).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith : 1 + R ≤ 33) 2) hKC0)
    have hT := loop_W X (M3.nOf X (S R)) (M3.nOf X (S R)) (GchiKer χ X R) a d b' b v (by positivity)
      (by positivity) (by positivity) hg (fun γ β => (slots_of_growth hKN0 (hN R hR hR') a d b' b v γ β).2)
      (fun γ β => (slots_of_growth hKN0 (hN R hR hR') a d b' b v γ β).1)
    have hT' : |tT (gLoop X (M3.nOf X (S R)) (M3.nOf X (S R)) (GchiKer χ X R) a d b' b v) 2| ≤
        Kl X * (KC * 33 ^ 2 * KN * KN) * (3 + enorm4 z) ^ (4 + mN + mN) := by
      refine hT.trans (le_of_eq ?_)
      simp only [pow_add]; ring
    exact pt_decay zero_le_one (by positivity) hw (by norm_num) (by simp) hT' (fun _ => by linarith)

end YMFlow.M3.Proofs.Annulus
